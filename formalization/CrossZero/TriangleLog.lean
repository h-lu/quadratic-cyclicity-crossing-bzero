module

public import CrossZero.TriangleInterior

@[expose] public section

/-! The upper end contributes an arbitrarily large logarithm to the
reduced moment. We only integrate up to a fixed interior test point. -/
noncomputable section
open Set Filter Topology Real MeasureTheory
namespace CrossZero.Power.Upper.Triangle

variable {S : Data} {M Q r t L R K D : ℝ}

lemma far_adjust (h : Window S M) (hl : S.U/2 ≤ r) (hu : r < S.U)
    (he : gap S ≤ side S r^2) : r/(64*side S r^2) ≤ adjust S r := by
  have hp := h.saddle.pos
  have hr : 0 < r := by linarith
  have hs := side_pos h.saddle hu
  have hc := (coef_bounds h hr hu.le).1
  have ha : 1/2 ≤ r/S.U := (le_div_iff₀ hp).mpr (by linarith)
  have hh : 1/8 ≤ coef S r := by linarith
  have hb : r/2 ≤ r-central S := by linarith [h.saddle.central_lt,h.large]
  have hd : denom S r ≤ 4*side S r^2 := by
    linarith [(denom_bounds h hr hu.le).2,Z_upper h hr hu.le]
  rw [show r/(64*side S r^2) = (r/2*(1/8))/(4*side S r^2) by ring]
  have ht := mul_le_mul hb hh (by norm_num) ((half_pos hr).le.trans hb)
  exact div_le_div₀ ((by positivity : 0 ≤ r/2*(1/8)).trans ht) ht (denom_pos h hr hu.le) hd

lemma far_rise (h : Window S M) (hq : 0 < Q) (hu : Q ≤ S.U)
    (hl : S.U/2 ≤ r) (hr : r < S.U)
    (he : 2*S.U*(side S Q^2 + gap S) ≤ side S r^2) :
    (1/64) * (1/(S.U-r)) ≤ mu S Q r * adjust S r := by
  have hp := h.saddle.pos
  have ha : 1 ≤ r := by linarith [h.large]
  have hb := zero_lt_one.trans_le ha
  have hw := W_lo h ha
  have hh := width_lower h hq hu hb hr.le
    (he.trans (le_mul_of_one_le_left (sq_nonneg _) hw))
  have hs := side_pos h.saddle hr
  have hg : gap S ≤ side S r ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ 2*S.U-1 by linarith [h.large])
      (show 0 ≤ side S Q ^ 2 + gap S from add_nonneg (sq_nonneg _) h.above.le)]
  have hm : side S r/r ≤ mu S Q r := by
    rw [mu,density,mul_one]
    exact div_le_div_of_nonneg_right
      (hh.trans (le_mul_of_one_le_left (width_nonneg _ _ _) hw)) hb.le
  refine le_trans ?_ (mul_le_mul hm (far_adjust h hl hr hg) (by positivity) (mu_nn _ _ hb))
  have ht := sub_pos.mpr hr
  rw [show side S r = (S.U-r)/S.U by rw [side,sub_div,div_self hp.ne']]
  field_simp
  linarith [h.large]

theorem log_bound (h : Window S M) (hq : 0 < Q) (hu : Q ≤ S.U)
    (ht : S.U/2 < t) (ht' : t < S.U)
    (he : 2*S.U*(side S Q^2 + gap S) ≤ side S t^2) :
    (1/64)*(log (S.U-S.U/2)-log (S.U-t)) ≤ reduced S Q + 8*mass S Q := by
  have hp := h.saddle.pos
  let f := fun r => mu S Q r * adjust S r + 8*mu S Q r
  have hi : IntervalIntegrable f volume S.l S.U :=
    (adjust_int h Q).add ((mu_int h Q).const_mul 8)
  have hn : 0 ≤ᵐ[volume.restrict (Ioc S.l S.U)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hr' := h.saddle.basic.lp.trans hr.1
    change 0 ≤ mu S Q r * adjust S r + 8*mu S Q r
    linarith [mul_le_mul_of_nonneg_left (adjust_lower h hr' hr.2) (mu_nn S Q hr')]
  have ha : S.l ≤ S.U/2 := by linarith [h.saddle.basic.lt,h.large]
  have hj : (∫ r in S.l..S.U, f r) = reduced S Q + 8*mass S Q := by
    unfold f
    rw [intervalIntegral.integral_add (adjust_int h Q) ((mu_int h Q).const_mul 8),
      intervalIntegral.integral_const_mul]
    rfl
  rw [← hj,← Melnikov.log_integral ht ht',← intervalIntegral.integral_const_mul]
  refine le_trans ?_ (intervalIntegral.integral_mono_interval ha ht.le ht'.le hn hi)
  have hc : ContinuousOn (fun r => 1/(S.U-r)) (uIcc (S.U/2) t) := by
    rw [uIcc_of_le ht.le]
    exact continuousOn_const.div (continuousOn_const.sub continuousOn_id)
      (fun _ hr => (sub_pos.mpr (hr.2.trans_lt ht')).ne')
  have hs : uIcc (S.U/2) t ⊆ uIcc S.l S.U := by
    rw [uIcc_of_le ht.le,uIcc_of_le h.saddle.span]
    exact Icc_subset_Icc ha ht'.le
  refine intervalIntegral.integral_mono_on ht.le (hc.intervalIntegrable.const_mul _) (hi.mono_set hs) ?_
  intro r hr
  have hy : side S t ≤ side S r :=
    sub_le_sub_left (div_le_div_of_nonneg_right hr.2 hp.le) _
  have hz := side_pos h.saddle ht'
  refine (far_rise h hq hu hr.1 (hr.2.trans_lt ht')
    (he.trans ((sq_le_sq₀ hz.le (hz.le.trans hy)).mpr hy))).trans ?_
  exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (mu_nn _ _ ((half_pos hp).trans_le hr.1)))

end CrossZero.Power.Upper.Triangle
