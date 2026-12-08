#!/usr/bin/env python3
"""Numerical homotopy continuation for Section 7, open question 1 (regular normals).

Run from the repository root with a Python that has numpy and scipy (about one minute):

    python3 papers/homotopy.py

The start system is the target (7, 4, 1, 1, 4) of Theorem 2. Its 22 affine solutions, the five
real pentagons, their six complex partners and all their negatives, are tracked along the complex
arc gamma(t) = (1 - t) source + t target + i t (1 - t) bend to each target. A target counts only if
one tracking attempt gives 22 distinct endpoints. Focused targets perturb (7, 4, 1, 1, 4) and the
broad targets with five pentagons. Targets are normalized to total area 1. With the default seed the
run tracks 4,000 broad and 4,000 focused targets, none exactly reflection-symmetric, recovers 22
distinct endpoints at every one, and finds 1, 3 and 5 pentagons at 3,740, 2,068 and 2,192 targets.
This is numerical evidence, not a proof.
"""
import argparse
import sys
from collections import Counter
from pathlib import Path

import numpy as np

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
from check import KAPPA as K, cubic, quartic  # noqa: E402

# Unscaled edge matrix: cone areas are x * (L x) up to the factor 2 sin(2 pi / 5), which the
# normalization of every target to total area 1 absorbs.
L = np.roll(np.eye(5), 1, axis=1) + np.roll(np.eye(5), -1, axis=1) - K * np.eye(5)
CONTROL = (7, 4, 1)


def F(x):
    return x * (x @ L)


def jacobian(x):
    return x[..., :, None] * L + (x @ L)[..., :, None] * np.eye(5)


def branch_roots(data):
    """All 11 affine solutions with positive scale, from every complex root of P and Q."""
    aa, bb, cc = data
    for ratio in np.roots(cubic(aa, bb, cc)):
        z = np.sqrt(complex(cc / (ratio + 1 - K)))
        t = K * ratio + bb / cc - 1 + bb * (1 - K) / (cc * ratio)
        yield np.array((t, ratio, 1, 1, ratio)) * z
    for ratio in np.roots(quartic(aa, bb, cc)):
        m = ratio - 2 * K
        t = 2 * K * (ratio ** 2 - 2 * K * ratio + 1) / m
        height = 4 * (1 - K) * (ratio - 1 - K) * (ratio ** 2 - 2 * K * ratio + 1) / m ** 2
        z = np.sqrt(complex(aa / ((ratio + 1 - K) * height)))
        e = np.sqrt(complex(1 - cc * height / aa))
        delta = -m * e
        yield np.array((t, ratio + delta, 1 + e, 1 - e, ratio - delta)) * z
        yield np.array((t, ratio - delta, 1 - e, 1 + e, ratio + delta)) * z


def solve(matrix, rhs):
    return np.linalg.solve(matrix, rhs[..., None])[..., 0]


def paths(start, source, target, bend, max_step=0.10):
    """Follow every start along the complex arc, with second-order prediction and Newton."""
    x = start.copy()
    t = np.zeros(len(x))
    step = np.full(len(x), max_step)
    travel = target - source
    for _ in range(2500):
        active = np.flatnonzero((t < 1) & (step >= 1e-9))
        if len(active) == 0:
            break
        previous, now = x[active], t[active, None]
        next_t = np.minimum(1, now + step[active, None])
        dt = next_t - now
        value = source + next_t * travel + 1j * next_t * (1 - next_t) * bend
        matrix = jacobian(previous)
        speed = solve(matrix, travel + 1j * (1 - 2 * now) * bend)
        accel = solve(matrix, -2j * bend - 2 * F(speed))
        estimate = previous + dt * speed + (dt ** 2 / 2) * accel
        updated = estimate.copy()
        for _ in range(6):
            updated -= solve(jacobian(updated), F(updated) - value)
        residual = np.max(abs(F(updated) - value), axis=1)
        correction = np.max(abs(updated - estimate), axis=1)
        motion = np.max(abs(updated - previous), axis=1)
        good = (residual < 3e-11) & (correction < 0.15 * motion + 2e-8)
        accept, retry = active[good], active[~good]
        x[accept], t[accept] = updated[good], next_t[good, 0]
        step[accept] = np.minimum(max_step, 1.5 * step[accept])
        step[retry] *= 0.5
    return x[t == 1]


def endpoint_summary(roots, target):
    """Number of distinct endpoints and number of convex pentagons among them."""
    unique = []
    for root in roots:
        if not any(np.max(abs(root - other)) < 3e-7 for other in unique):
            unique.append(root)
    admissible = [
        root.real for root in unique if np.max(abs(root.imag)) < 1e-8 and
        min(root.real) > 0 and min(L @ root.real) > 0 and
        np.max(abs(F(root.real) - target)) < 3e-10
    ]
    return len(unique), len(admissible)


def targets(rng, count):
    """Broad targets: log-uniform, two simplex laws, perturbations of (7,4,1,1,4) and of the slice."""
    anchor = np.array((7, 4, 1, 1, 4))
    for index in range(count):
        match index % 5:
            case 0:
                target = np.exp(rng.uniform(-7, 7, 5))
            case 1:
                target = rng.dirichlet(np.full(5, 0.45))
            case 2:
                target = anchor * np.exp(rng.normal(0, 0.50, 5))
            case 3:
                aa, bb = rng.uniform((3, 2.9), (17, 7))
                target = np.array((aa, bb, 1, 1, bb)) * np.exp(rng.normal(0, 0.08, 5))
            case 4:
                target = rng.dirichlet(np.full(5, 2.0))
        yield target / target.sum()


def sweep(count, focus, seed):
    aa, bb, cc = CONTROL
    source = np.array((aa, bb, cc, cc, bb), dtype=float)
    total = source.sum()
    source /= total
    half = np.asarray(list(branch_roots(np.array(CONTROL) / total)), dtype=complex)
    start = np.concatenate((half, -half))
    assert len(start) == 22
    assert np.max(abs(F(start) - source)) < 1e-12
    assert all(abs(np.linalg.det(jacobian(start))) > 1e-8)
    assert endpoint_summary(start, source) == (22, 5)
    rng = np.random.default_rng(seed)
    bends = np.random.default_rng(seed + 1)
    high_counts = [source]
    best, sample = 0, None

    def focused_targets():
        # Perturb, across scales, the broad targets where five pentagons were found.
        anchors = tuple(high_counts)
        for _ in range(focus):
            anchor = anchors[rng.integers(len(anchors))]
            sigma = 10 ** rng.uniform(-2.0, 0.25)
            target = anchor * np.exp(rng.normal(0, sigma, 5))
            yield target / target.sum()

    def count_target(target):
        # Retry with smaller steps until one attempt recovers all 22 endpoints; the count then
        # comes from that complete attempt alone.
        found = 0
        for max_step in (0.10, 0.05, 0.025):
            bend = bends.normal(0, 0.25, 5)
            try:
                endpoints = paths(start, source, target, bend, max_step)
            except np.linalg.LinAlgError:
                continue
            recovered, positive = endpoint_summary(endpoints, target)
            if recovered == len(start):
                return True, positive
            found = max(found, positive)
        return False, found

    for name, stream in (("Broad", targets(rng, count)), ("Focused", focused_targets())):
        complete, incomplete = Counter(), Counter()
        for target in stream:
            recovered, found = count_target(target)
            (complete if recovered else incomplete)[found] += 1
            if name == "Broad" and recovered and found >= 5:
                high_counts.append(target)
            if found > best:
                best, sample = found, target
        print(f"{name} targets with 22 distinct endpoints: {sum(complete.values()):,}, "
              f"counts {dict(sorted(complete.items()))}")
        print(f"{name} targets with incomplete tracking: {sum(incomplete.values()):,}, "
              f"counts {dict(sorted(incomplete.items()))}")
    print(f"Largest observed {best}; example {sample}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--broad", type=int, default=4000)
    parser.add_argument("--focus", type=int, default=4000)
    parser.add_argument("--seed", type=int, default=261021533)
    args = parser.parse_args()
    sweep(args.broad, args.focus, args.seed)
