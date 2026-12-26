module

import CrossZero

/-! Print the checked statement hierarchy without any proof terms.
Run from the project root with `lake env lean reports/Statements.lean`. -/
set_option format.width 108
set_option pp.proofs false

/- Fields and the compactification -/
#print CrossZero.QuadField
#print CrossZero.QuadField.eval
#check CrossZero.QuadField.norm_sq_eq
#print CrossZero.X_B
#print CrossZero.q
#print CrossZero.Y
#check CrossZero.Y_eval
#check CrossZero.Y_sub_base
#print CrossZero.PoincareDisc
#print CrossZero.poincareEmbed
#check CrossZero.PoincareDisc.dist_eq_arccos
#print CrossZero.equatorPos
#check CrossZero.H_eq
#print CrossZero.chain
#print CrossZero.boundary
#print CrossZero.tube
#print CrossZero.InTube
#print CrossZero.cycleHausdorffDist

/- Period, section and weight -/
#print CrossZero.IsPeriodicOrbit
#print CrossZero.IsLimitCycle
#print CrossZero.IsMinimalPeriodParam
#print CrossZero.IsFirstReturnMap
#print CrossZero.returnMultiplicity
#print CrossZero.limitCycleMultiplicity
#print CrossZero.IsHyperbolic
#print CrossZero.cycleMultiplicityIn
#print CrossZero.N
#print CrossZero.RepresentsReturn
#check CrossZero.N_by_returns
#print CrossZero.ReturnOrder
#check CrossZero.returnOrder
#print CrossZero.Realizes
#print CrossZero.CompleteList
#print CrossZero.maxDistance
#print CrossZero.ListedSequence

/- Theorem 1 -/
#print CrossZero.capacity
#print CrossZero.cyclicity
#print CrossZero.fixedCount
#print CrossZero.UniformUpper
#print CrossZero.SharpAt
#print CrossZero.FixedBases
#print CrossZero.Theorem1
#check CrossZero.theorem1
#check CrossZero.theorem1_sequence
#check CrossZero.theorem1_orbits

/- Theorem 2 -/
#print CrossZero.q₀
#print CrossZero.Bstar
#print CrossZero.kInf
#print CrossZero.bound
#print CrossZero.Params.field
#print CrossZero.Params.norm₂
#print CrossZero.Params.n
#print CrossZero.ProjectionUpper
#print CrossZero.ProjectionSharp
#print CrossZero.Theorem2
#check CrossZero.theorem2
#check CrossZero.theorem2_orbits

/- Theorem 3 -/
#print CrossZero.Qmax
#print CrossZero.Segment
#print CrossZero.FirstHit
#print CrossZero.Bottom
#print CrossZero.Surrounds
#print CrossZero.Transition.line
#print CrossZero.Transition.μ
#print CrossZero.Transition.sweep
#print CrossZero.Transition.UpperSaddle
#print CrossZero.Transition.Homoclinic
#print CrossZero.Transition.NearSet
#print CrossZero.Transition.Mutual
#print CrossZero.Transition.Converges
#print CrossZero.Transition.Approaches
#print CrossZero.Transition.Tracks
#print CrossZero.Transition.Nondegenerate
#print CrossZero.Transition.Listed
#print CrossZero.Transition.Diagram
#print CrossZero.Transition.Scenario
#print CrossZero.Transition.Encloses
#print CrossZero.Transition.Arrangement
#print CrossZero.Transition.Physical
#print CrossZero.Theorem3
#check CrossZero.theorem3
#check CrossZero.theorem3_path
#check CrossZero.theorem3_orbits
#check CrossZero.Transition.Nondegenerate.returns
#check CrossZero.Transition.Diagram.returns

/- Theorem 4 -/
#print CrossZero.Distance.Family
#print CrossZero.Distance.coeffDist
#print CrossZero.Distance.setDist
#print CrossZero.Distance.trade
#print CrossZero.Distance.Attains
#print CrossZero.Theorem4
#check CrossZero.theorem4
#check CrossZero.theorem4_orbits

/- Theorem 21 -/
#print CrossZero.upperTurn
#print CrossZero.Reaches
#print CrossZero.hit
#print CrossZero.Params.shot
#print CrossZero.Params.arrival
#print CrossZero.Params.FL
#print CrossZero.Params.FR
#print CrossZero.Params.regular
#print CrossZero.Params.passes
#print CrossZero.Params.f
#print CrossZero.Params.D
#print CrossZero.Params.openTurn
#print CrossZero.Mixed.chosen
#print CrossZero.Cusp.Triple
#print CrossZero.Cusp.Solves
#print CrossZero.Cusp.InRange
#print CrossZero.Cusp.Nearby
#print CrossZero.Cusp.Cycle
#print CrossZero.Cusp.Approaches
#print CrossZero.Cusp.Physical
#print CrossZero.Cusp.imageAt
#print CrossZero.Cusp.chartD
#print CrossZero.Cusp.PassageEquations
#print CrossZero.Theorem21
#check CrossZero.theorem21
#check CrossZero.theorem21_orbits
#check CrossZero.Cusp.triple_coordinate
#check CrossZero.Cusp.Cycle.returns
#check CrossZero.theorem21_passages

/- Theorem 25 -/
#print CrossZero.Radius.z₀
#print CrossZero.Radius.sym
#print CrossZero.Radius.psi
#print CrossZero.Radius.dot
#print CrossZero.Radius.grad
#print CrossZero.Radius.Equations
#print CrossZero.Radius.foot
#print CrossZero.Radius.multiplier
#print CrossZero.Radius.square
#print CrossZero.Radius.root
#print CrossZero.Radius.closest
#print CrossZero.Radius.Rfix
#print CrossZero.Radius.Rall
#print CrossZero.Radius.scalar
#print CrossZero.Radius.eligible
#print CrossZero.Radius.three
#print CrossZero.Radius.Nearest
#print CrossZero.Radius.Maximum
#print CrossZero.Radius.Threshold
#print CrossZero.Radius.Exact
#print CrossZero.Radius.Winner
#print CrossZero.Theorem25
#check CrossZero.theorem25
#check CrossZero.theorem25_orbits

/- All six theorems -/
#check CrossZero.main_theorems
