module

public import CrossZero.PathGround

@[expose] public section

/-! The endpoint actions on the chosen path satisfy a strict
inequality. The bound for the exponential uses rational arithmetic. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Transition
open Horizontal UpperArc
variable {a b c h r v t y u g δ s β ε γ ξ θ Q : ℝ} {p : Settings}

def leftAction (g : ℝ) := ordinaryValue (leftP g,uL)
def rightAction (g : ℝ) := ordinaryValue (rightP g,uR)

lemma primitive (ho : Ordinary p y) (hg : p.g = 0) :
    p.b^2 * ordinaryValue (p,y) =
      -Real.log (1-p.b*(1/y))-p.b*(1/y) := by
  have ht := one_div_nonneg.mpr ho.1.le
  have hd : Continuous (dual p) := by unfold dual;fun_prop
  have hc : ContinuousOn (inverseRate p) (Icc (0:ℝ) (1/y)) :=
    continuousOn_id.div hd.continuousOn (fun s hs => (ho.2 s hs).ne')
  let F (t : ℝ) := -Real.log (1-p.b*t)-p.b*t
  have hF : ∀ t ∈ uIcc (0:ℝ) (1/y), HasDerivAt F (p.b^2*inverseRate p t) t := by
    rw [uIcc_of_le ht]
    intro t h
    have hh : 1-p.b*t ≠ 0 := by simpa [dual,hg] using (ho.2 _ h).ne'
    have hu := (hasDerivAt_id' t).const_mul p.b
    refine ((((hu.const_sub 1).log hh).neg).sub hu).congr_deriv ?_
    simp only [inverseRate,dual,hg,zero_mul,add_zero]
    field_simp
    ring
  have hx := intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((hc.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) ht).const_mul (p.b^2))
  rw [intervalIntegral.integral_const_mul] at hx
  simpa [F,ordinaryValue,initial] using hx

lemma exp_lower : 9 < Real.exp (μ*(uL+uR)) := by
  have he : 9 < Real.exp (↑(16:ℕ)*(3/20)) := by
    rw [Real.exp_nat_mul]
    exact lt_of_lt_of_le (by norm_num) (pow_le_pow_left₀
      (by norm_num : (0:ℝ) ≤ 3/20+1) (Real.add_one_le_exp (3/20)) 16)
  refine he.trans (Real.exp_lt_exp.mpr ?_)
  norm_num [μ]
  linarith [L_bounds.1,root_diff]

lemma action_gap : rightAction 0 < leftAction 0 := by
  have hL : 0 < 1+μ*uR := by have := R_pos;have := μ_pos;positivity
  have hR : 0 < 1-μ*uL := by unfold μ;linarith [L_bounds.2]
  have hh : (1+μ*uR)/(1-μ*uL) < 9 := by
    rw [div_lt_iff₀ hR]
    unfold μ
    linarith [root_diff,L_bounds.2]
  have he := (Real.log_lt_iff_lt_exp (div_pos hL hR)).mpr (hh.trans exp_lower)
  rw [Real.log_div hL.ne' hR.ne'] at he
  have hl := primitive left_ord rfl
  have hr := primitive right_ord rfl
  change (-μ)^2 * leftAction 0 = -Real.log (1- -μ*(1/uL))- -μ*(1/uL) at hl
  change (- -μ)^2 * rightAction 0 = -Real.log (1- - -μ*(1/uR))- - -μ*(1/uR) at hr
  rw [neg_sq,L_inv,neg_mul,sub_neg_eq_add,sub_neg_eq_add] at hl
  rw [neg_neg,R_inv] at hr
  apply (mul_lt_mul_iff_right₀ (sq_pos_of_pos μ_pos)).mp
  linarith

end CrossZero.Transition
