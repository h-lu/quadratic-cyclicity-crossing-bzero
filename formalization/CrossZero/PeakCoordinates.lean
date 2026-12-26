module

public import CrossZero.PeakVelocity

@[expose] public section

/-! The power coordinate is invertible at every regular turn.
The factor converting a derivative in logarithmic height back to Q is positive. -/
noncomputable section
open Set Filter Topology Real
open scoped ContDiff
namespace CrossZero.UpperArc.Peak
open Horizontal Saddle
variable {a c v : ℝ} {K : Set BasePoint} {n J N : ℕ}
  {b : Chart K (n+1)} {w : Weight b (N+1)} {x : Family}

namespace Shot
variable (f : Shot w c v a J)

def param (p : Settings) (Q : ℝ) := (f.e.E p - Q*(c*p.m)^2)^((J:ℝ)⁻¹)
def factor (x : Family) := (c*x.1.m)^2 / x.2^J

lemma top_eq (x : Family) : f.top x = (f.e.E x.1-x.2^J)/(c*x.1.m)^2 := rfl

include f in
lemma factor_pos (hm : 0 < x.1.m) (ht : 0 < x.2) : 0 < factor (J := J) (c := c) x :=
  div_pos (pow_pos (mul_pos f.exit.scale hm) _) (pow_pos ht _)

lemma param_eq (hm : 0 < x.1.m) :
    f.e.E x.1 - f.top x*(c*x.1.m)^2 = x.2^J := by
  rw [top_eq,div_mul_cancel₀ _ (pow_ne_zero _ (mul_pos f.exit.scale hm).ne'),sub_sub_cancel]

lemma param_top (hm : 0 < x.1.m) (ht : 0 < x.2) : f.param x.1 (f.top x) = x.2 := by
  have hj := f.power
  rw [param,f.param_eq hm,← Real.rpow_natCast,← Real.rpow_mul ht.le,
    mul_inv_cancel₀ (by positivity),Real.rpow_one]

lemma param_deriv (hm : 0 < x.1.m) (ht : 0 < x.2) : HasDerivAt (f.param x.1)
    (-x.2/(J:ℝ)*factor (J := J) (c := c) x) (f.top x) := by
  have hp := (f.param_eq hm).trans_gt (pow_pos ht _)
  have h := (((hasDerivAt_id' (f.top x)).mul_const ((c*x.1.m)^2)).const_sub
    (f.e.E x.1)).rpow_const (p := (J:ℝ)⁻¹) (Or.inl hp.ne')
  apply h.congr_deriv
  have he := f.param_top hm ht
  rw [param] at he
  rw [Real.rpow_sub_one hp.ne',he,f.param_eq hm,factor]
  ring

lemma top_param (hm : 0 < x.1.m) (ht : 0 < x.2) :
    ∀ᶠ z in 𝓝 (f.top x), f.top (x.1,f.param x.1 z) = z := by
  have hp := (f.param_eq hm).trans_gt (pow_pos ht _)
  have hc : ContinuousAt (fun z => f.e.E x.1-z*(c*x.1.m)^2) (f.top x) := by fun_prop
  filter_upwards [hc.eventually (lt_mem_nhds hp)] with z hz
  simp only [top_eq,param,root_pow f.power hz,sub_sub_cancel,
    mul_div_cancel_right₀ _ (pow_ne_zero _ (mul_pos f.exit.scale hm).ne')]

lemma back {F : ℝ → ℝ} {s : ℝ} (hm : 0 < x.1.m) (ht : 0 < x.2)
    (h : HasDerivAt (fun t => F (f.top (x.1,t))) s x.2) :
    HasDerivAt F (s*(-x.2/(J:ℝ)*factor (J := J) (c := c) x)) (f.top x) := by
  apply (h.comp_of_eq _ (f.param_deriv hm ht) (f.param_top hm ht).symm).congr_of_eventuallyEq
  filter_upwards [f.top_param hm ht] with z hz
  simp only [Function.comp_apply,hz]

end Shot
end CrossZero.UpperArc.Peak
