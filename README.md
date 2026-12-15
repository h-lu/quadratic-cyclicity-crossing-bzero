# Uniform cyclicity as two saddles of a quadratic center escape to infinity

**Crossing B = 0.** Read the [69-page manuscript](output/pdf/crossing.pdf), or browse the [TeX source](paper/core.tex) and [figures](figures). The repository contains the complete source for this version.

## Main results

- In a fixed spherical tube about the limiting hemicycle, there are at most three limit cycles, counted with multiplicity. This is a local cyclicity result, not a bound for the whole plane.
- For each fixed sufficiently small B, the outer boundary has cyclicity two on the negative side and three at zero and on the positive side. A single perturbation path exhibits three hyperbolic cycles persisting through zero between a saddle-loop event and a fold.
- On the negative side, writing D = −B > 0, the paper determines the sharp perturbation radius for three cycles in the tube; it is asymptotic to D/√2. It also gives a separate sharp asymptotic bound for how far the three cycles must spread from the finite saddle chain.

See the companion [Crossing B = 1 repository](https://github.com/h-lu/quadratic-cyclicity-crossing-b1) for a different boundary transition.

## Build and verify

From the root directory:

```sh
sha256sum -c SHA256SUMS
make -j1 clean verify
```

Use GNU Make, latexmk, pdfLaTeX, and a TeX Live installation with amsart, Latin Modern, mathtools, booktabs, graphicx, xcolor, hyperref and microtype. The build is offline once these dependencies are installed. It uses the included vector figures and writes `output/pdf/crossing.pdf`. Different TeX or font versions may change the PDF bytes; `make pdf` still checks the compilation log on such systems.

The optional [figure script](figures/diagrams.py) uses Python 3, NumPy, SciPy and Matplotlib. The figures illustrate the results; the proofs are in the manuscript.
