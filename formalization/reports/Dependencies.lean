module

import CrossZero
import Lean

/-! A second pass that reads dependencies from the kernel types and values.
No axiom extension cache is used. The listed paths are shortest chains
of constant references, allowing references in types as well as bodies.
This inspection file is outside the theorem library. -/
open Lean Elab Command

set_option maxHeartbeats 0 in
run_cmd do
  -- A normal module import hides proof terms. Request the full private view for this audit.
  let env ← Lean.importModules #[{module := `CrossZero}] {} (level := .private)
  let kernel := env.toKernelEnv
  let mut source : Std.HashMap Name Name := {}
  let mut repeated : Nat := 0
  let mut queue : Array Name := #[]
  for m in env.header.moduleNames, data in env.header.moduleData do
    unless (`CrossZero).isPrefixOf m || (`FourCycles).isPrefixOf m do continue
    for c in data.constants do
      let some k := kernel.find? c.name | throwError "Missing {c.name}"
      unless c.type == k.type && c.value? (allowOpaque := true) == k.value? (allowOpaque := true) do
        throwError "Kernel type or value mismatch for {c.name} in {m}"
      if source.contains c.name then
        repeated := repeated + 1
      else
        source := source.insert c.name m
      queue := queue.push c.name
  let mut edges : Std.HashMap Name (Array Name) := {}
  let mut axs : Std.HashSet Name := {}
  while !queue.isEmpty do
    let c := queue.back!
    queue := queue.pop
    if edges.contains c then continue
    let some info := kernel.find? c | throwError "Missing kernel declaration {c}"
    if let .axiomInfo _ := info then
      unless #[`propext, `Classical.choice, `Quot.sound].contains c do
        throwError "Unexpected axiom {c}"
      axs := axs.insert c
    let mut deps := #[]
    for dep in info.getUsedConstantsAsSet do
      deps := deps.push dep
      unless edges.contains dep do queue := queue.push dep
    edges := edges.insert c (deps.qsort Name.lt)
  logInfo m!"Checked {source.size + repeated} kernel types and values, {repeated} repeated entries"
  logInfo m!"{source.size} distinct local and vendored declarations, {edges.size} in their reference closure"
  logInfo m!"Axioms from kernel declarations {axs.toArray.qsort Name.lt}"
  let tests : Array (Name × Array Name) := #[
    (`CrossZero.theorem1, #[`CrossZero.uniform_upper, `CrossZero.negative_upper,
      `CrossZero.capture, `CrossZero.Params.high_multiplicity, `CrossZero.fixed_sharp,
      `CrossZero.limitCycleMultiplicity_eq_returnMultiplicity]),
    (`CrossZero.uniform_geometric, #[`FourCycles.one_nest]),
    (`CrossZero.theorem2, #[`CrossZero.UpperArc.Projection.high, `CrossZero.Mixed.triple,
      `CrossZero.Mixed.triple_shots]),
    (`CrossZero.theorem3, #[`CrossZero.Transition.realizations,
      `CrossZero.Transition.Setup.Route.birth_orbit, `CrossZero.Transition.Half.close,
      `CrossZero.Transition.Past.close, `CrossZero.Transition.past_clock,
      `CrossZero.Transition.saddle_near, `CrossZero.Transition.Setup.Route.nondegenerate_fold,
      `CrossZero.Transition.nondegenerate, `CrossZero.Transition.Diagram.fold_count]),
    (`CrossZero.theorem4, #[`CrossZero.Distance.lower_bounds, `CrossZero.Distance.attain,
      `CrossZero.Distance.fixed_triangle, `CrossZero.Power.Upper.Triangle.three]),
    (`CrossZero.theorem21, #[`CrossZero.Cusp.assemble, `CrossZero.Cusp.ranked_high,
      `CrossZero.Cusp.closed_high, `CrossZero.Cusp.anchor_count,
      `CrossZero.Cusp.arrival_analytic, `FourCycles.Flow.analytic_along]),
    (`CrossZero.theorem25, #[`CrossZero.Radius.exact_radii,
      `CrossZero.Radius.fixed_expansion, `CrossZero.Radius.free_relative]),
    (`CrossZero.theorem1_orbits, #[`CrossZero.fixed_bases,`CrossZero.Realizes.list]),
    (`CrossZero.theorem2_orbits, #[`CrossZero.select_images,`CrossZero.theorem2]),
    (`CrossZero.theorem4_orbits, #[`CrossZero.full_weight,`CrossZero.uniform_upper]),
    (`CrossZero.theorem25_orbits, #[`CrossZero.Radius.exact_radii,`CrossZero.Realizes.list]),
    (`CrossZero.theorem3_orbits, #[`CrossZero.theorem3_path,
      `CrossZero.Transition.Scenario.arrangement, `CrossZero.Transition.Half.close]),
    (`CrossZero.theorem21_passages, #[`CrossZero.theorem21_orbits,
      `CrossZero.Params.high_open, `CrossZero.Cusp.triple_coordinate]),
    (`CrossZero.N_by_returns, #[`CrossZero.exists_isFirstReturnMap_of_periodicOrbit,
      `CrossZero.limitCycleMultiplicity_eq_returnMultiplicity]),
    (`CrossZero.main_theorems, #[`CrossZero.theorem1, `CrossZero.theorem2, `CrossZero.theorem3,
      `CrossZero.theorem4, `CrossZero.theorem21, `CrossZero.theorem25, `CrossZero.Dulac.noncontracting,
      `CrossZero.Params.vertical_hits, `CrossZero.Params.phase_drift, `FourCycles.Flow.analytic_along])]
  for (root, goals) in tests do
    let mut parents : Std.HashMap Name Name := {}
    parents := parents.insert root root
    let mut todo := #[root]
    let mut mods : Std.HashSet Name := {}
    let mut vendor : Std.HashSet Name := {}
    let mut i := 0
    while i < todo.size do
      let c := todo[i]!
      i := i + 1
      let some m := source[c]? | throwError "Not in the project {c}"
      if (`CrossZero).isPrefixOf m then mods := mods.insert m else vendor := vendor.insert m
      for dep in edges[c]! do
        if source.contains dep && !parents.contains dep then
          parents := parents.insert dep c
          todo := todo.push dep
    logInfo m!"{root}: {parents.size} names in {mods.size} CrossZero and {vendor.size} FourCycles modules"
    if root == `CrossZero.main_theorems then
      for c in #[`FourCycles.one_nest, `CrossZero.Params.high_geometric, `CrossZero.uniform_geometric] do
        if parents.contains c then throwError "Unexpected reliance on {c}"
        logInfo m!"No reference from {root} to {c}"
    for goal in goals do
      unless parents.contains goal do
        logError m!"No path from {root} to {goal}"
        continue
      let mut path := [goal.toString]
      let mut c := goal
      while c != root do
        c := parents[c]!
        path := c.toString :: path
      logInfo (String.intercalate " → " path)
