# Uniform cyclicity as two saddles of a quadratic center escape to infinity

**Crossing $B=0$: a sharp local bound of three limit cycles, a path that follows the same three cycles through the transition, and an exact perturbation threshold for the third cycle.**

[Read the 69-page paper](output/pdf/crossing.pdf) · [Browse the TeX source](paper/core.tex) · [Build and verify](#build-and-verify)

## What changes at $B=0$?

Consider the quadratic center family

$$
\dot{x}=-y+Bx^2,\qquad \dot{y}=x(1+y).
$$

For $B<0$, the outer boundary of the period annulus is a finite two-saddle loop: a straight segment on $y=-1$ joins the saddles $(\pm 1/\sqrt{-B},-1)$, and a parabolic arc joins them above. As $B\uparrow0$ the two saddles move to infinity. In the compactified plane the limiting boundary $H$ consists of the closure of $y=-1$ and the upper semicircle at infinity. For small $B>0$ the boundary has the same underlying set, but the types of the two horizontal singularities change.

The question is not how many periodic ovals the unperturbed center has. It is **how many isolated cycles one nearby quadratic field can have near the changing boundary**, which perturbations give a third cycle, and how those cycles move as $B$ varies.

![Outer boundaries for negative, zero, and positive B, with illustrative periodic ovals](figures/boundaries-readme.png)

*Figure 1 from the paper. The gray ovals illustrate the unperturbed period annuli; they are not the three isolated cycles of the perturbed system.*

## What the paper proves

| Result | What it means |
| --- | --- |
| **One uniform bound on both sides** | A single spherical tube around $H$ and a single coefficient neighborhood work across $B=0$ for arbitrary perturbations in the full 12-coefficient quadratic family. The tube contains at most **three cycles counted with multiplicity**. Three distinct hyperbolic cycles in one field attain the bound. |
| **A different answer at a fixed negative base** | With $B_0<0$ fixed and the neighborhood and tube allowed to shrink around that specific field and its own boundary, the cyclicity is **two**. At zero and at fixed small $B_0>0$ it is **three**. The fixed-base and uniform counts answer different questions. |
| **When the third cycle is possible** | In a five-parameter normalization the paper fixes $(B,k,\alpha)$ and varies $(b,\delta)$. It gives the sharp maximum (one, two, or three) in every parameter region, including the boundary cases. The same field attains the applicable maximum with distinct hyperbolic cycles. In a three-cycle region there is a unique small pair $(b,\delta)$ giving a triple cycle at large turning height. |
| **The same three cycles cross zero** | Keep the perturbation fixed and increase only $B$. At a negative value $B_h$, a third cycle is born from a loop of the upper saddle. All three coexist and continue through zero. At a positive value $B_f$, the **two outer cycles merge and disappear** in a nondegenerate fold; the innermost one survives. |
| **How far to perturb a negative base** | Write $B=-D$ with $D>0$. In the fixed tube around $H$, the maximum is two at or below an exact coefficient-space threshold and three strictly above it. The threshold is asymptotic to $D/\sqrt2$ when all coefficients are free, and to $D$ when the original $x^2$ coefficient of the first equation is held fixed. |
| **How close three cycles can stay to the finite loop** | For three distinct cycles approaching $H$, the largest of their three Hausdorff distances from the finite loop cannot be asymptotically smaller than $D$. This leading constant is attained at perturbation cost asymptotic to $D$. At the smallest cost scale $D/\sqrt2$, the best possible distance is instead of order $\sqrt D$. The paper gives the sharp trade-off between these regimes. |

**Scope.** All counts concern the specified boundary tube, not the whole plane. Multiplicity is the order of the zero of the first-return displacement. Three distinct hyperbolic cycles therefore have total multiplicity three.

## What controls the transition?

Let $q=1+y$. From the same high turning point of $q$, follow the trajectory forward and backward to one transverse section. The two arrival heights agree precisely when the orbit closes. The proof controls the zeros and critical points of their difference in the **same field**, across the finite-saddle and infinite-height regimes. This gives the count with multiplicity directly; it does not infer it from a global bound on distinct cycles.

One practical way to read the parameter result is to set $k=0$ and keep $\alpha\ne0$. When $b$ and $\delta$ are free, the sharp maxima for the **normalized** parameter $B<0$, $B=0$, and $B>0$ are respectively **2, 1, and 3**. This slice result is not the fixed-base cyclicity of the unperturbed field. On the small positive side with $\alpha\ne0$ and $k\ge0$, the three-cycle region ends at the strict threshold $k<k_\infty(B,\alpha)$, with $k_\infty(B,\alpha)\sim B\alpha^2$.

## Reading guide

| To find | Go to |
| --- | --- |
| Uniform count and fixed-base cyclicity | [Theorem 1, p. 2](output/pdf/crossing.pdf#page=2) |
| Complete normalized parameter table | [Theorem 2, p. 3](output/pdf/crossing.pdf#page=3) |
| Saddle-loop birth, passage through $B=0$, and outer fold | [Theorem 3, p. 4](output/pdf/crossing.pdf#page=4) and [§11, p. 52](output/pdf/crossing.pdf#page=52) |
| Sharp coefficient-cost versus Hausdorff-distance trade-off | [Theorem 4, p. 4](output/pdf/crossing.pdf#page=4) and [§12, p. 58](output/pdf/crossing.pdf#page=58) |
| Unique triple cycle in a three-cycle slice | [Theorem 21, p. 48](output/pdf/crossing.pdf#page=48) |
| Exact negative-side perturbation radius | [Theorem 25, p. 63](output/pdf/crossing.pdf#page=63) |

Related boundary transitions in the same family: [Crossing $B=1/2$](https://github.com/h-lu/quadratic-cyclicity-crossing-bhalf) and [Crossing $B=1$](https://github.com/h-lu/quadratic-cyclicity-crossing-b1).

## Build and verify

Run from the repository root:

```sh
sha256sum -c SHA256SUMS
make -j1 clean verify
```

Use GNU Make, latexmk, pdfLaTeX, and TeX Live with amsart, Latin Modern, mathtools, booktabs, graphicx, xcolor, hyperref and microtype. The build works offline once dependencies are installed. It uses the supplied vector figures and writes `output/pdf/crossing.pdf`.

| Command | Result |
| --- | --- |
| `make pdf` | Compile the manuscript and check the LaTeX log. |
| `make verify` | Verify the supplied files, rebuild the PDF, and check the hashes again. |
| `make clean` | Remove the intermediate `build/` directory. |

The reference build uses pdfTeX 1.40.28 (TeX Live 2025) and latexmk 4.87. Other TeX or font versions may produce a different PDF checksum; use `make pdf` to build without requiring an exact byte match. The optional [figure script](figures/diagrams.py) uses Python 3, NumPy, SciPy and Matplotlib. Build verification checks the files and PDF, not the mathematical proofs; those are in the paper.
