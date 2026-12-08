# Cone-volume multiplicity for pentagons

> [!IMPORTANT]
> **Author and AI disclosure.** Yale Thomas is an amateur, not a trained mathematician. This
> repository and its paper were developed with heavy AI assistance from the Gemini, Claude and
> Codex model families across conjecture development, proofs, Lean 4 formalization,
> computational verification, review across model families and writing. The paper has not
> been peer-reviewed by human mathematicians. Lean 4 checks the registered capstones with the
> standard axioms. Read every paper-only proof and every citation with that in mind.
> Yale Thomas takes responsibility for publishing the repository, its results and its text.

For regular pentagon normals, every positive reflection-symmetric cone-volume target
`(a, b, c, c, b)`, singular targets included, has at most five pentagon solutions, and
`(7, 4, 1, 1, 4)` has exactly five, all nonsingular. For the rational normals with half-angle
tangents `(0, 1/109, 56/85, -850/49, -33/16)`, the target `(9, 140, 88708, 11122, 21)` has seven
distinct nonsingular pentagons. For any five normals in general position in the plane, every
fiber has at most eleven elements, which proves the finiteness half of the Baumbach–Chen–Henk
conjecture in that case.

## Paper and explainer

- Paper [PDF](papers/pentagon-cone-volume-multiplicity.pdf)
  ([Markdown](papers/pentagon-cone-volume-multiplicity.md),
  [LaTeX](papers/pentagon-cone-volume-multiplicity.tex)).
- Explainer [PDF](papers/pentagon-cone-volume-multiplicity-explainer.pdf)
  ([Markdown](papers/pentagon-cone-volume-multiplicity-explainer.md),
  [LaTeX](papers/pentagon-cone-volume-multiplicity-explainer.tex)).

## Build and check

Install Git, Bash and Elan. The `lean-toolchain` file pins the Lean version.
The Python scripts need Python 3 with `numpy`, `scipy`, `sympy` and `matplotlib`.
Building PDFs also requires pdfLaTeX with TikZ. Run from the repository root.

```sh
lake exe cache get
./scripts/check.sh
python3 papers/check.py
python3 papers/homotopy.py
python3 papers/build.py
python3 papers/build.py --explainer
```

The Lean check treats warnings as errors and audits the axioms of all 7 registered
capstones. The Python verifier checks the regular fibers in floating point, the chamber
identities exactly over `Q(√5)`, and the seven-pentagon certificate and rank conditions in exact
rational arithmetic. `homotopy.py` reproduces the continuation run of Section 7 in about a
minute. The builder regenerates both figures and treats warnings in the final LaTeX pass as errors.

## Lean modules and registered results

- [`Geometry/PentagonConeVolume`](Minimal/Geometry/PentagonConeVolume.lean):
  `regular_pentagon_reflection_card_le_five` (Theorem 1),
  `regular_pentagon_five_nonsingular_solutions` (Theorem 2),
  `regular_pentagon_74114_minimal_integer` (Remark 1),
  `regular_triangle_coneVolume_unique` and `regular_square_coneVolume_continuum`
  (Proposition 1).
- [`Geometry/SevenPentagons`](Minimal/Geometry/SevenPentagons.lean):
  `seven_distinct_nonsingular_pentagons` (Theorem 3), with
  `rational_five_normals_general_position` as a supporting capstone.

Lean defines the triangle and square cone volumes by their closed forms and certifies the
Jacobian sign counts of Theorems 2 and 3 in aggregate. The general-position capstone checks unit
length, positive consecutive cross products and pairwise non-parallel normals; `check.py`
verifies that the normals make a single counterclockwise turn. The eleven-point bound
(Theorem 4), Lemma 2, Corollaries 2 and 3, the chamber structure of Section 4 and the numerical
evidence of Section 7 are paper proofs or Python checks, not Lean results. In Corollary 3,
`check.py` certifies seven real and four nonreal branches with disjoint opposite-sign boxes,
while Theorem 4 supplies the degree bound of 11 that makes those boxes exhaustive.

## License

The Lean source, scripts, and build configuration use the MIT License. The paper, explainer,
and figures use CC BY 4.0. See [LICENSE](LICENSE).
