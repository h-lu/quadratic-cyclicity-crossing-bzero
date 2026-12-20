# Sources and permissions

The only third-party proof sources bundled here are Alex Gerko’s [FourCycles](vendor/FourCycles) modules, distributed under the [BSD Zero Clause licence (0BSD)](vendor/LICENSE). The [upstream licence](https://github.com/agerko1729/hilbert-16-quadratic/blob/01071278ca1967fa0933a0a9ba58d9a193069f71/LICENSE) and copyright notice are reproduced unchanged. The licence applies to that material.

## Toolchain and dependencies

[Lean 4.36.0](https://github.com/leanprover/lean4/tree/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9) and [Mathlib 4.36.0](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) are external. Mathlib is the only direct Lake dependency. [lake-manifest.json](lake-manifest.json) records the exact revisions of Mathlib and its dependencies. Both local libraries are built from the sources in this directory.

## Author’s code

Haibo Lu has authorized public inclusion of the six ports in [CrossZero/Reuse](CrossZero/Reuse) in this release. This authorization grants no new software licence. The [input hashes and selected lines](reuse-sources.tsv) identify the source excerpts from the author’s [crossing B=1/2 project](https://github.com/h-lu/quadratic-cyclicity-crossing-bhalf). The ports use CrossZero imports and namespaces and omit sections specific to the earlier paper.

* Defs, Flow and Poincare port the twelve-coefficient field with Euclidean norm, ODE uniqueness, smooth joint solutions on a neighbourhood of an existing compact solution segment, minimal period, transverse first returns, isolation, multiplicity invariance, Floquet formula and affine conjugacy with a **positive** time rescaling. They build on the author's [double-saddle code](https://github.com/h-lu/quadratic-hamiltonian-double-saddle/tree/a006a288277f768672139de2d58df51666369df2/formalization) (Lean 4.36.0, same Mathlib). The latter's coefficient norm is the sup norm. Its Hamiltonian boundary arguments require different geometry. The port uses the Euclidean variant throughout.
* PoincareDisc retains the closed hemisphere with angular metric, embedding, H, open tube, Hausdorff distance, uniform continuity of induced near-identity actions and transfer lemmas. Removed the other paper's parabolic graphic and comparison. Its hemicycle equals the closed set described by `hemicycle_eq_closed`, so both horizontal endpoints are included.
* Model retains the unperturbed field, chart, reversibility and explicit shear normalization. The auxiliary p equals 2B−1. The bound in `exists_chart_normalization` is for every base B₀<1. The positivity and coefficient bounds are proved in that theorem. Its last estimate contains |B₀−1/2| and does not supply the sharp small-B coefficient asymptotics. Neither the other paper's classification nor its sweep path is imported.
* PeriodicGlue retains periodic extension of a closed ODE segment and concatenation of two solution arcs. The endpoints must match, and the derivative must be that of the same field on each segment. The existence and location of such arcs require separate proofs.

[FiniteFlow.lean](CrossZero/FiniteFlow.lean) adapts the solution operator proof in the same CrossBHalf source as [Reuse/Flow.lean](CrossZero/Reuse/Flow.lean). The derivative argument calls `contDiffAt_nemytskii_nat` at order n+1. It keeps local solution curves on the whole closed time interval, their initial values and the integral and derivative identities. It omits the separate variational formula. This finite-order form permits the coefficient fields built from previously constructed invariant graphs.

Lines 13–42 of the author's `I41/Nest.lean` (source SHA-256 `e2ee49df3fe1778a1f45883ab8461047de34bc4cdcbaf59952b6cbf4b66fff02`) give the coefficient translation in [NestCount.lean](CrossZero/NestCount.lean).

## FourCycles

The [Palomar entry PALOMAR-2026-12-14-000041 v1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-14-000041&version=1) identifies [Alex Gerko’s source](https://github.com/agerko1729/hilbert-16-quadratic/tree/01071278ca1967fa0933a0a9ba58d9a193069f71) at commit `01071278ca1967fa0933a0a9ba58d9a193069f71`. Upstream uses Lean 4.35 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.

The three modules `PhysicalFlights`, `SelectionProof` and `SignedReduction` require the entire 946-file [source closure](vendor/FourCycles). Lake builds these modules from source. [The patch](vendor/evidence/lean436.patch) updates elaboration in eight files. [The offline checker](vendor/check.py) undoes it in a temporary directory and compares the originals to the [upstream digests](vendor/evidence/upstream.sha256). It checks the licence and scans every vendored Lean file for forbidden mechanisms. The exact upstream whitespace is retained. Neither Challenge nor the plane theorem is imported.

In [NestCount.lean](CrossZero/NestCount.lean), the proof checks equality of field evaluations, nonconstant orbit images, and isolation by containment in an open neighbourhood. The bounded connected component condition agrees definitionally. The present proof locates the common equilibrium with `surrounds_centre`, independently of I₄¹ geometry. Only the single-nest consequence is applied, to the actual common mark. It requires no nondegeneracy hypothesis on our field. The subsequent transfer to the original coefficients uses the positive clock and the induced affine action on the whole spherical disc.

The five-case multiplicity predicate in `FourCycles.Multiplicity` is used there as part of an extremal-parameter argument. That argument does not give a bound on the sum of return-map orders at an arbitrary fixed field. In particular the conclusion of `uniform_geometric` cannot replace `UniformUpper`.

## Other uses of the same FourCycles sources

The five direct imports from FourCycles are the three in [NestCount.lean](CrossZero/NestCount.lean) above and the following two. Both additional modules already belong to the same pinned, recompiled 946-file dependency set.

* [DulacDisk.lean](CrossZero/DulacDisk.lean) imports `FourCycles.OrderedFour`. The proof of `Dulac.noncontracting` uses the disk return, its multiplier and the sign near a sink. Its inputs are an actual periodic orbit enclosing an equilibrium of negative divergence and a horizontal direction of the quadratic part. The proof converts the orbit in both directions and identifies the trace with the divergence. [Phase.lean](CrossZero/Phase.lean) verifies the horizontal direction for the signed field. [CentralStrip.lean](CrossZero/CentralStrip.lean) uses `Frame.surrounds_ray` for the two vertical rays. These arguments supply intermediate periodic images and intersection facts. Counting orders still uses the local field and its own first returns.
* [CuspFlight.lean](CrossZero/CuspFlight.lean) imports `FourCycles.FlowAlong`. Its `analytic_along` theorem supplies a real analytic solution operator near an existing compact solution segment. The segment, first hit, absence of earlier hits, continuity of the hitting time and nonzero terminal velocity come from the local passage proofs. Uniqueness along that segment and the scalar implicit function theorem identify the analytic endpoint with the actual moving first hit. The cusp equations, their rank, localization, counting and the splitting into three cycles are proved in CrossZero.

The auditors in [Audit.lean](Audit.lean) count imported source modules and traverse private and public declarations of both libraries. [check_export.py](check_export.py) uses only the executables distributed with the pinned toolchain and the Python standard library. These checks add no dependency to any theorem.

## References in the checked terms

[Dependencies.lean](reports/Dependencies.lean) reads constant references from the types and values in the kernel environment. Its [output](reports/dependencies.txt) distinguishes the import graph from the declarations used by the results. The separate `uniform_geometric` reaches `FourCycles.one_nest`. The conjunction `main_theorems` has no reference path to `one_nest`, `Params.high_geometric` or `uniform_geometric`. Its paths include `Dulac.noncontracting`, `Params.vertical_hits` and `FourCycles.Flow.analytic_along`. In particular the theorem on the fixed perturbation path, `theorem3`, uses no FourCycles declaration. The full build still checks the earlier geometric result and all the sources it imports.
