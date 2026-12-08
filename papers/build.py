#!/usr/bin/env python3
"""Build the figures, the paper and the explainer for pentagon-cone-volume-multiplicity.

Run from the repository root with a Python that has numpy, scipy, sympy and matplotlib (or pass
`python3 build.py` from inside `papers/`):

    python3 papers/build.py              # figures + paper
    python3 papers/build.py --explainer  # figures + explainer

The figures are written to figures/ as vector PDF and SVG. Each PDF is compiled twice with
SOURCE_DATE_EPOCH=0, so the output is reproducible. The build fails if the final LaTeX pass
reports an overfull or underfull box, an undefined reference or any other warning; auxiliary files
are removed afterwards.
"""
import os
import re
import subprocess
import sys
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.patches  # noqa: E402
import matplotlib.pyplot as plt  # noqa: E402
import numpy as np  # noqa: E402

PAPER_DIR = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(PAPER_DIR))
import md2tex  # noqa: E402
import check as C  # noqa: E402

STEM = "pentagon-cone-volume-multiplicity"
SRC = PAPER_DIR / (STEM + ".md")
OUT = PAPER_DIR / (STEM + ".tex")
EXPLAINER_SRC = PAPER_DIR / (STEM + "-explainer.md")
EXPLAINER_OUT = PAPER_DIR / (STEM + "-explainer.tex")
FIG = PAPER_DIR / "figures"
WARN = re.compile(r"Overfull|Underfull|undefined|Warning|^! ")

WEDGE = ("#e6a83e", "#5695da", "#af94da", "#e58172", "#55b69f")
INK = "#202c39"
MUTED = "#5b6876"
BLUE, BLUE_FILL = "#2c6382", "#dcecf3"
ORANGE, ORANGE_FILL = "#a43a14", "#f8c49d"

plt.rcParams.update({
    "font.family": "serif",
    "font.serif": ["DejaVu Serif"],
    "mathtext.fontset": "cm",
    "font.size": 9,
    "axes.linewidth": 0.6,
    "xtick.major.width": 0.6,
    "ytick.major.width": 0.6,
    "svg.fonttype": "path",
    "svg.hashsalt": STEM,
    "pdf.compression": 9,
})


def save(fig, name):
    FIG.mkdir(exist_ok=True)
    fig.savefig(FIG / (name + ".pdf"), metadata={"CreationDate": None, "ModDate": None})
    fig.savefig(FIG / (name + ".svg"), metadata={"Date": None})
    plt.close(fig)
    path = FIG / (name + ".svg")
    path.write_text("\n".join(ln.rstrip() for ln in path.read_text().splitlines()) + "\n")


def draw_pentagon(ax, h, normals, origin=(0.0, 0.0), colors=WEDGE, edge=1.0):
    v = C.pentagon_vertices(h, normals) + np.asarray(origin)
    o = np.asarray(origin)
    for i in range(5):
        tri = np.array([o, v[i - 1], v[i]])
        ax.fill(tri[:, 0], tri[:, 1], color=colors[i], ec="white", lw=0.7, zorder=1)
    ax.fill(v[:, 0], v[:, 1], fc="none", ec=INK, lw=edge, joinstyle="round", zorder=2)
    ax.plot(*o, "o", ms=3.2, mfc=INK, mec="white", mew=0.6, zorder=3)
    return v


def figure_five():
    """The five pentagons with regular normals and cone volumes (7, 4, 1, 1, 4)."""
    fiber = C.five_pentagons()
    sym = [f for f in fiber if f[1] == "symmetric"]
    low = [f for f in fiber if f[1] == "asymmetric" and f[0] < 4.3]
    high = [f for f in fiber if f[1] == "asymmetric" and f[0] > 4.3]
    order = [low[0], high[0], sym[0], high[1], low[1]]
    shapes = [C.pentagon_vertices(h, C.REGULAR_NORMALS) for _, _, h in order]
    width = max(np.ptp(v[:, 0]) for v in shapes)
    gap = 0.55
    fig, ax = plt.subplots(figsize=(6.5, 2.35), layout="constrained")
    x = 0.0
    for idx, ((r, kind, h), v) in enumerate(zip(order, shapes)):
        left, right = v[:, 0].min(), v[:, 0].max()
        origin = (x + (width - (right - left)) / 2 - left, 0.0)
        draw_pentagon(ax, h, C.REGULAR_NORMALS, origin)
        sign = "+" if np.linalg.det(C.jacobian(h)) > 0 else "-"
        label = rf"$r\approx{r:.3f}$, $\det>0$" if sign == "+" else rf"$r\approx{r:.3f}$, $\det<0$"
        ymin = min(s[:, 1].min() for s in shapes)
        ax.text(x + width / 2, ymin - 0.32, label, ha="center", va="top", fontsize=7.5,
                color=MUTED)
        x += width + gap
    ymin = min(s[:, 1].min() for s in shapes)
    ymax = max(s[:, 1].max() for s in shapes)
    handles = [matplotlib.patches.Patch(color=col, label=str(area))
               for col, area in zip(WEDGE, (7, 4, 1, 1, 4))]
    fig.legend(handles=handles, loc="outside lower center", ncol=5, frameon=False,
               fontsize=7.5, handlelength=1.0, handleheight=1.0, columnspacing=1.2,
               title="cone volumes, counterclockwise from the edge with normal (1, 0)",
               title_fontsize=7.5)
    ax.set_xlim(-0.1, x - gap + 0.1)
    ax.set_ylim(ymin - 0.85, ymax + 0.1)
    ax.set_aspect("equal")
    ax.axis("off")
    save(fig, "fig1_five_pentagons")


def figure_phase():
    """Fiber sizes for regular normals and targets (a, b, c, c, b), in units c = 1."""
    fig, (left, right) = plt.subplots(1, 2, figsize=(6.5, 2.75), layout="constrained",
                                      gridspec_kw={"width_ratios": [1, 1.45]})
    y = np.linspace(1e-6, C.B_CUSP - 1e-9, 260)
    lo, hi = np.array([C.symmetric_bounds(v) for v in y]).T
    left.fill_between(y, np.maximum(0, lo), hi, color=BLUE_FILL, lw=0)
    left.plot(y, hi, color=BLUE, lw=1)
    left.plot(y, np.where(lo > 0, lo, np.nan), color=BLUE, lw=1)
    cusp = (C.B_CUSP, C.sym_a(((2 * C.KAPPA - 1) * C.B_CUSP ** 2) ** (1 / 3), C.B_CUSP))
    left.plot(*cusp, "o", ms=3, color=BLUE)
    left.annotate("cusp", cusp, xytext=(0.43, 0.225), fontsize=7.5, color=BLUE,
                  arrowprops={"arrowstyle": "-", "color": BLUE, "lw": 0.6})
    left.text(0.36, 0.045, "3", color=BLUE, fontsize=10, ha="center")
    left.text(0.13, 0.17, "1", fontsize=10, ha="center")
    left.set(xlim=(0, 0.6), ylim=(0, 0.25))
    left.set_title("symmetric branch (cubic)", fontsize=8.5)

    y = np.sort(np.r_[C.B_STAR, C.B_LIMIT, np.linspace(C.B0 + 1e-9, 4.65, 400)])
    rows = [C.asymmetric_bounds(v) for v in y]
    lo = np.array([r[0] for r in rows])
    hi = np.array([r[1] for r in rows])
    fold = np.array([np.nan if r[2] is None else r[2] for r in rows])
    right.fill_between(y, lo, hi, color=BLUE_FILL, lw=0)
    right.plot(y, np.where(y < C.B_LIMIT, lo, np.nan), color=BLUE, lw=1)
    right.plot(y, hi, color=BLUE, lw=1, label="pitchfork")
    mask = y >= C.B_STAR
    right.fill_between(y[mask], hi[mask], fold[mask], color=ORANGE_FILL, lw=0)
    right.plot(y[mask], fold[mask], color=ORANGE, lw=1, label="asymmetric fold")
    right.plot([C.B_STAR], [C.A_STAR], "o", ms=3, color=INK)
    right.annotate("tangency", (C.B_STAR, C.A_STAR), xytext=(3.12, 7.6), fontsize=7.5,
                   arrowprops={"arrowstyle": "-", "color": INK, "lw": 0.6})
    right.plot([4], [4], "o", ms=3.6, color=BLUE)
    right.annotate(r"$(a,b)=(4,4)$", (4, 4), xytext=(4.06, 3.3), fontsize=7.5)
    right.plot([4], [7], "o", ms=3.6, color=ORANGE)
    right.annotate(r"$(a,b)=(7,4)$", (4, 7), xytext=(3.62, 8.55), fontsize=7.5,
                   arrowprops={"arrowstyle": "-", "color": ORANGE, "lw": 0.6})
    right.annotate("5", (4.4, 8.2), xytext=(4.5, 7.35), color=ORANGE, fontsize=10,
                   arrowprops={"arrowstyle": "-", "color": ORANGE, "lw": 0.6})
    right.text(3.7, 3.7, "3", color=BLUE, fontsize=10)
    right.text(3.3, 6.0, "1", fontsize=10)
    right.set(xlim=(2.95, 4.65), ylim=(0, 9.8))
    right.set_title("asymmetric branch (quartic)", fontsize=8.5)
    right.legend(frameon=False, loc="lower left", fontsize=7.5)
    for ax in (left, right):
        ax.set_xlabel(r"$b/c$")
        ax.set_ylabel(r"$a/c$")
        ax.spines[["right", "top"]].set_visible(False)
        ax.tick_params(labelsize=7.5)
    save(fig, "fig2_phase_diagram")


def build_figures():
    figure_five()
    figure_phase()


PREAMBLE = md2tex.PREAMBLE.replace("\\usepackage{tikz}", "\\usepackage{tikz}\n\\usepackage{graphicx}")

FIGURES = {
    "figures/fig1_five_pentagons.svg": ("fig:five", "0.98\\linewidth"),
    "figures/fig2_phase_diagram.svg": ("fig:phase", "0.98\\linewidth"),
}


def place_figures(tex):
    """Turn each Markdown image paragraph into a floating figure with a caption."""
    text = tex.read_text()
    for path, (label, width) in FIGURES.items():
        head = "!\\href{" + path + "}{"
        start = text.find(head)
        if start < 0:
            continue
        end = text.index("\n\n", start)
        caption = text[start + len(head):end].rstrip()
        assert caption.endswith("}")
        caption = caption[:-1]
        pdf = path[:-4] + ".pdf"
        block = ("\\begin{figure}[t]\n\\centering\n\\includegraphics[width=%s]{%s}\n"
                 "\\caption{%s}\n\\label{%s}\n\\end{figure}" % (width, pdf, caption, label))
        text = text[:start] + block + text[end:]
    tex.write_text(text)


def compile_pdf(tex):
    """Compile twice reproducibly, fail on any log warning, and remove auxiliary files."""
    env = dict(os.environ, SOURCE_DATE_EPOCH="0", FORCE_SOURCE_DATE="1")
    for _ in range(2):
        subprocess.run([md2tex.pdflatex(), "-interaction=nonstopmode", "-halt-on-error",
                        tex.stem + ".tex"], cwd=tex.parent, check=True,
                       stdout=subprocess.DEVNULL, env=env)
    log = tex.with_suffix(".log").read_text(errors="replace")
    bad = [ln for ln in log.splitlines() if WARN.search(ln)]
    for ext in (".aux", ".log", ".out"):
        tex.with_suffix(ext).unlink(missing_ok=True)
    if bad:
        sys.exit("LaTeX reported:\n" + "\n".join(bad))


def unnumber(tex, heading):
    text = tex.read_text()
    marker = "\\section{" + heading + "}"
    if text.count(marker) != 1:
        sys.exit("expected one section " + heading)
    tex.write_text(text.replace(marker, "\\section*{" + heading + "}"))


def main():
    build_figures()
    if "--explainer" in sys.argv[1:]:
        graphics = {path: "\n\\includegraphics[width=%s]{%s}\n" % (w, path[:-4] + ".pdf")
                    for path, (_, w) in FIGURES.items()}
        md2tex.main(EXPLAINER_SRC, EXPLAINER_OUT, preamble=PREAMBLE, explainer_figures=graphics)
        compile_pdf(EXPLAINER_OUT)
    else:
        md2tex.main(SRC, OUT, preamble=PREAMBLE)
        place_figures(OUT)
        unnumber(OUT, "Formal verification and code availability")
        compile_pdf(OUT)


if __name__ == "__main__":
    main()
