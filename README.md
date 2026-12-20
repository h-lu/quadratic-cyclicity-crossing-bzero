# Sharp local cyclicity and a saddle-loop-to-fold transition across B = 0 in a quadratic center family

[![Lean 4.36 verification](https://github.com/h-lu/quadratic-cyclicity-crossing-bzero/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/h-lu/quadratic-cyclicity-crossing-bzero/actions/workflows/lean.yml)

**Crossing $B=0$: a sharp local bound of three limit cycles, a path that follows the same three cycles through the transition, and an exact perturbation threshold for the third cycle.**

[Read the 56-page paper](output/pdf/crossing.pdf) · [Download the paper sources](output/source/B0-stage3-final.tar.gz) · [Lean formalization](#lean-formalization) · [Build and verify](#build-and-verify)

**Version: 19 December 2026.** The previous 69-page release remains available under the [archived tag](https://github.com/h-lu/quadratic-cyclicity-crossing-bzero/tree/cross-bzero-69p-post-review-v1).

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

## Lean formalization

The Lean 4 formalization covers **Theorems 1, 2, 3, 4, 21 and 25** of the [56-page manuscript](output/pdf/crossing.pdf). The declaration [`CrossZero.main_theorems`](formalization/CrossZero/PaperWitness.lean#L63-L65) combines their six proofs in paper order. The [statement guide](formalization/THEOREMS.md) relates the mathematical hypotheses and quantifiers to the Lean definitions. The proof is organized around these results, with no claim of a separate Lean verification for every intermediate lemma in the paper.

| Theorem | Local result | Lean declaration |
| --- | --- | --- |
| [1](paper/intro.tex#L65) | Sharp uniform bound with multiplicity and fixed-base cyclicities | [`CrossZero.theorem1`](formalization/CrossZero/TheoremOne.lean#L11) |
| [2](paper/intro.tex#L122) | Sharp counts for each normalized parameter slice | [`CrossZero.theorem2`](formalization/CrossZero/TheoremTwo.lean#L62) |
| [3](paper/intro.tex#L171) | Saddle-loop birth, continuation through zero and fold under one fixed perturbation | [`CrossZero.theorem3`](formalization/CrossZero/TheoremThree.lean#L26) |
| [4](paper/intro.tex#L199) | Sharp trade-off between coefficient distance and whole-orbit Hausdorff distance | [`CrossZero.theorem4`](formalization/CrossZero/TheoremFour.lean#L47) |
| [21](paper/uniquecusp.tex#L13) | Unique high triple cycle in each three-cycle slice and its splitting | [`CrossZero.theorem21`](formalization/CrossZero/TheoremTwentyOne.lean#L29) |
| [25](paper/separation.tex#L355) | Exact perturbation radii for free and fixed coefficients | [`CrossZero.theorem25`](formalization/CrossZero/TheoremTwentyFive.lean#L23) |

With [Elan](https://github.com/leanprover/elan) installed, run the following from the repository root.

```sh
cd formalization
export LEAN_NUM_THREADS=2
lake exe cache get
./check.sh --clean
```

The [Lean workflow](.github/workflows/lean.yml) uses Lean 4.36.0 and [pinned Mathlib dependencies](formalization/lake-manifest.json). It checks the [vendored sources and licence](formalization/REUSE.md), scans for placeholders, rebuilds both local libraries, audits the six proofs and their conjunction, and runs `leanchecker --fresh`. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. See the [verification guide](formalization/README.md) for the scope of the checks and earlier reports.

The earlier local replay of the complete library was interrupted. On GitHub, the badge links to the current verification history.

## Build and verify

```sh
make -j1 verify
```

The reference build uses GNU Make, latexmk, pdfLaTeX, TeX Live and Poppler's `pdfinfo`. The command checks the supplied file hashes, compiles from the vector figures, checks the LaTeX log, and compares the rebuilt PDF byte for byte with the release PDF. With a different TeX distribution, `make typeset` allows a normal rebuild without requiring byte identity. This checks reproducibility of the document, not the proofs.
