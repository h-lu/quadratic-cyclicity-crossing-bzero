module

public import CrossZero.PowerMoments

@[expose] public section

/-! Power majorants on compact positive intervals. -/
noncomputable section
open Set Filter Topology Real MeasureTheory
namespace CrossZero.Power

variable {l U p C r : ℝ} {f : ℝ → ℝ}

lemma half_power (hr : 0 < r) (p : ℝ) : √(r^p) = r^(p/2) := by
  rw [Real.sqrt_eq_rpow,← Real.rpow_mul hr.le,show p*(1/2) = p/2 by ring]

lemma power_integrable (hl : 0 < l) (hU : 0 < U) (p : ℝ) :
    IntervalIntegrable (fun r : ℝ => r^p/r) volume l U := by
  have hc : ContinuousOn (fun r : ℝ => r^p/r) (Ioi 0) := fun r hr =>
    ((Real.continuousAt_rpow_const r p (.inl (ne_of_gt hr))).div
      continuousAt_id (ne_of_gt hr)).continuousWithinAt
  exact (hc.mono (show uIcc l U ⊆ Ioi (0:ℝ) from
    fun _ h => (lt_min hl hU).trans_le h.1)).intervalIntegrable

lemma power_integral (hl : 0 < l) (hu : l ≤ U) (hp : p ≠ 0) :
    (∫ r in l..U, r^p/r) = U^p/p-l^p/p := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => x^p/p) ?_
    (power_integrable hl (hl.trans_le hu) _)
  intro x hx
  rw [uIcc_of_le hu] at hx
  have he := (hl.trans_le hx.1).ne'
  exact ((Real.hasDerivAt_rpow_const (p := p) (.inl he)).div_const p).congr_deriv
    (by rw [Real.rpow_sub_one he,mul_div_cancel_left₀ _ hp])

lemma majorant (hl : 0 < l) (hu : l ≤ U) (hp : p ≠ 0) (hi : IntervalIntegrable f volume l U)
    (h : ∀ r ∈ Icc l U, f r ≤ C * (r^p/r)) :
    (∫ r in l..U, f r) ≤ C * (U^p/p-l^p/p) := by
  rw [← power_integral hl hu hp,← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on hu hi
    ((power_integrable hl (hl.trans_le hu) _).const_mul C) h

lemma majorant_pos (hl : 0 < l) (hu : l ≤ U) (hp : 0 < p)
    (hC : 0 ≤ C) (hi : IntervalIntegrable f volume l U)
    (h : ∀ r ∈ Icc l U, f r ≤ C * (r^p/r)) : (∫ r in l..U, f r) ≤ C * (U^p/p) :=
  (majorant hl hu hp.ne' hi h).trans (mul_le_mul_of_nonneg_left
    (sub_le_self _ (div_nonneg (Real.rpow_nonneg hl.le _) hp.le)) hC)

lemma majorant_neg (hl : 0 < l) (hu : l ≤ U) (hp : p < 0)
    (hC : 0 ≤ C) (hi : IntervalIntegrable f volume l U)
    (h : ∀ r ∈ Icc l U, f r ≤ C * (r^p/r)) : (∫ r in l..U, f r) ≤ C * (l^p/(-p)) := by
  refine (majorant hl hu hp.ne hi h).trans (mul_le_mul_of_nonneg_left ?_ hC)
  rw [div_neg]
  linarith [div_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (hl.trans_le hu).le p) hp.le]

end CrossZero.Power
