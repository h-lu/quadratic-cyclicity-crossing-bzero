module

public import CrossZero.RadiusFree

@[expose] public section

attribute [local instance 2000] CrossZero.QuadField.toEuclid._proof_2

/-! Identification with the scalar equation in (radiiEQ). -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Radius

def closest (β : ℝ) := sym β (foot β)
def Rfix (β : ℝ) := Real.sqrt (square (foot β))
def Rall (D : ℝ) := Real.sqrt ((D-root D)^2 + Rfix (root D)^2)

lemma square_nonneg (z : Z) : 0 ≤ square z := by
  unfold square dot
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_self_nonneg _)
    (mul_self_nonneg _)) (mul_self_nonneg _)) (mul_self_nonneg _)) (mul_self_nonneg _)

lemma fix_square (β : ℝ) : Rfix β ^ 2 = square (foot β) := Real.sq_sqrt (square_nonneg _)
lemma all_square (D : ℝ) : Rall D ^ 2 = (D-root D)^2+Rfix (root D)^2 :=
  Real.sq_sqrt (by positivity)
lemma fix_nonneg (β : ℝ) : 0 ≤ Rfix β := Real.sqrt_nonneg _
lemma all_nonneg (D : ℝ) : 0 ≤ Rall D := Real.sqrt_nonneg _

lemma dist_square (D β : ℝ) (z : Z) :
    ‖sym β z-X_B (-D)‖^2 = (D-β)^2 + square z := by
  rw [QuadField.norm_sq_eq]
  simp [sym,X_B,square,dot,z₀,Z.p,Z.l,Z.v,Z.r,Z.t]
  ring

lemma fix_dist (D : ℝ) : ‖closest D-X_B (-D)‖ = Rfix D := by
  have hh := dist_square D D (foot D)
  rw [sub_self,zero_pow (by decide : 2 ≠ 0),zero_add,← fix_square] at hh
  exact (sq_eq_sq₀ (norm_nonneg _) (fix_nonneg _)).mp hh

lemma all_dist (D : ℝ) : ‖closest (root D)-X_B (-D)‖ = Rall D := by
  have hh := dist_square D (root D) (foot (root D))
  rw [← fix_square,← all_square] at hh
  exact (sq_eq_sq₀ (norm_nonneg _) (all_nonneg _)).mp hh

def scalar (β : ℝ) := β + (1/2 : ℝ)*deriv (fun b => Rfix b ^ 2) β

lemma scalar_formula : ∀ᶠ β in 𝓝 0, scalar β = parameter (locus β) := by
  filter_upwards [foot_smooth.eventually (by simp),
    eventually_eventually_nhds.mpr solution] with β hc hs
  have hd := (hc.differentiableAt (by simp)).hasDerivAt
  have h₁ := psi_deriv (hasDerivAt_id' β) hd
  have he : (fun b => psi b (foot b)) =ᶠ[𝓝 β] fun _ => 0 := hs.mono fun _ h => h.2
  have h₂ := h₁.unique ((hasDerivAt_const β (0:ℝ)).congr_of_eventuallyEq he)
  have hh := (square_deriv hd).congr_of_eventuallyEq
    (show (fun b => Rfix b ^ 2) =ᶠ[𝓝 β] (fun b => square (foot b)) from
      Eventually.of_forall fix_square)
  rw [scalar,hh.deriv,hs.self_of_nhds.1,dot_smul,parameter,locus]
  dsimp
  linear_combination (multiplier β)*h₂

lemma scalar_root : ∀ᶠ D in 𝓝 0, scalar (root D) = D := by
  have ht : Tendsto root (𝓝 0) (𝓝 0) := by simpa using root_smooth.continuousAt.tendsto
  filter_upwards [ht.eventually scalar_formula,free_target] with D h hg
  exact h.trans hg.2

lemma root_scalar : ∀ᶠ β in 𝓝 0, root (scalar β) = β := by
  filter_upwards [scalar_formula,root_parameter] with β h hg
  rwa [h]

end CrossZero.Radius
