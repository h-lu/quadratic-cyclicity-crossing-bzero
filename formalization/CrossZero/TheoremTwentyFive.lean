module

public import CrossZero.RadiusRoots

@[expose] public section

attribute [local instance 2000] CrossZero.QuadField.toEuclid._proof_2 CrossZero.UniformUpper._proof_1

/-! Theorem 25, exact radii in coefficient space. -/
noncomputable section
open Filter Set Topology Asymptotics
namespace CrossZero
open Radius

/-- Equations (projroot) and (radiiEQ), with the analytic branches and
both one-sided expansions. `Exact` quantifies over every quadratic
field in the two closed balls and gives hyperbolic maximizing fields. -/
def Theorem25 : Prop :=
  foot 0 = z₀ ∧ multiplier 0 = 0 ∧ root 0 = 0 ∧
  AnalyticAt ℝ foot 0 ∧ AnalyticAt ℝ multiplier 0 ∧ AnalyticAt ℝ root 0 ∧
  (∀ᶠ β in 𝓝 0, Equations β (foot β) (multiplier β)) ∧
  (∀ᶠ x in 𝓝 seed, Equations x.1 x.2.1 x.2.2 → x.2.1 = foot x.1 ∧ x.2.2 = multiplier x.1) ∧
  (∀ᶠ D in 𝓝 0, scalar (root D) = D) ∧
  (∀ᶠ β in 𝓝 0, root (scalar β) = β) ∧
  Exact ∧
  ((fun d => Rfix d-(d-3/2*d^3)) =O[𝓝[>] 0] (fun d : ℝ => d^4)) ∧
  ((fun d => Rall d/(d/Real.sqrt 2)-(1-3/16*d^2)) =O[𝓝[>] 0] (fun d : ℝ => d^3))

theorem theorem25 : Theorem25 :=
  ⟨foot_zero,multiplier_zero,root_zero,foot_smooth.analyticAt,multiplier_smooth.analyticAt,
    root_smooth.analyticAt,solution,solution_unique,scalar_root,root_scalar,exact_radii,
    fixed_expansion,free_relative⟩

end CrossZero
