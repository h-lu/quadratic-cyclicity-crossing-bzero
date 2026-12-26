module

public import CrossZero.SaddlePrimitive

@[expose] public section

/-! A slowly varying weight on the bottom part of the saddle integral.
Its logarithmic derivative can be made smaller than any fixed constant. -/
noncomputable section
open Set Filter Topology Real
namespace CrossZero.Power.Upper

def cut (η r : ℝ) := 1/(1+100*r^η)
def rate (η r : ℝ) := η * cut η r * (1 - cut η r)
def price (S : Data) (η r : ℝ) := S.d/2 * cut η r + rate η r
def weighted (S : Data) (η r : ℝ) := cut η r * body S r
def cost (S : Data) (L η r : ℝ) :=
  radicand S r / side S r / 2 - L * price S η r * radicand S r +
    L * (1/4 - 3*side S r*cut η r) * tilt S r

variable {S : Data} {M r η L : ℝ}

lemma cut_mem (η : ℝ) (hr : 0 < r) : cut η r ∈ Ioc 0 1 := by
  unfold cut
  have := Real.rpow_pos_of_pos hr η
  exact ⟨by positivity,(div_le_one (by positivity)).mpr (by linarith)⟩

lemma cut_small (hη : 0 < η) (hr : 1 ≤ r) : cut η r ≤ 1/100 := by
  have := Real.one_le_rpow hr hη.le
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

lemma cut_near (hη : 0 < η) :
    ∃ t ∈ Ioo (0:ℝ) (1/2), ∀ r ∈ Ioc 0 t, 1/2 ≤ cut η r := by
  have hc : Continuous (fun r : ℝ => 1+100*r^η) :=
    continuous_const.add (continuous_const.mul (Real.continuous_rpow_const hη.le))
  have he : 1+100*(0:ℝ)^η < 2 := by rw [Real.zero_rpow hη.ne']; norm_num
  obtain ⟨t,ht,h⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1/2))).and
    ((hc.continuousAt.eventually (gt_mem_nhds he)).filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨t,ht,fun r hr => one_div_le_one_div_of_le ?_ ?_⟩
  · have := hr.1
    positivity
  exact (add_le_add_right (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr.1.le hr.2 hη.le)
    (by norm_num : (0:ℝ) ≤ 100)) _).trans (le_of_lt h)

lemma cut_deriv (η : ℝ) (hr : 0 < r) : HasDerivAt (cut η) (-rate η r / r) r := by
  have hc := (((Real.hasDerivAt_rpow_const (p := η) (.inl hr.ne')).const_mul 100).const_add 1)
  have hp : 0 < 1+100*r^η := by positivity
  refine ((hasDerivAt_const r (1:ℝ)).div hc hp.ne').congr_deriv ?_
  rw [Real.rpow_sub_one hr.ne',rate,cut]
  field_simp
  ring

lemma weighted_deriv (h : Saddle S M) (hr : 0 < r) (η : ℝ) :
    HasDerivAt (weighted S η)
      (rho S r * (3*cut η r*force S r - price S η r * radicand S r)) r := by
  refine ((cut_deriv η hr).mul (body_deriv h hr)).congr_deriv ?_
  rw [body_eq S hr,price]
  field_simp
  ring

lemma price_bound (hl : 0 < L) (hη : 0 < η) (hd : S.d ≤ η) (he : L*η ≤ 1/8)
    (hr : 0 < r) : L * price S η r ≤ 1/4 := by
  obtain ⟨hp,hu⟩ := cut_mem η hr
  have hh : price S η r ≤ 2*η := by
    unfold price rate
    nlinarith [mul_le_mul_of_nonneg_right hd hp.le,mul_nonneg hη.le (sq_nonneg (cut η r))]
  linarith [mul_le_mul_of_nonneg_left hh hl.le]

lemma cost_lower (h : Saddle S M) (hl : 0 < L) (hη : 0 < η) (hd : S.d ≤ η) (he : L*η ≤ 1/8)
    (hr : 0 < r) (hu : r < S.U) (hz : 0 ≤ radicand S r) :
    radicand S r / 4 + L * (1/4 - 3*side S r*cut η r)*tilt S r ≤ cost S L η r := by
  have hs := side_pos h hu
  have ht : side S r ≤ 1 := sub_le_self _ (div_pos hr h.pos).le
  have hm : radicand S r ≤ radicand S r / side S r :=
    (le_div_iff₀ hs).mpr (mul_le_of_le_one_right hz ht)
  unfold cost
  linarith [mul_le_mul_of_nonneg_right (price_bound hl hη hd he hr) hz]

lemma tilt_pos (h : Saddle S M) (hr : central S ≤ r) : 0 ≤ tilt S r :=
  sub_nonneg.mpr ((one_le_div h.center_inside.1).mpr hr)

lemma tilt_neg (h : Saddle S M) (hr : r ≤ central S) : tilt S r ≤ 0 :=
  sub_nonpos.mpr ((div_le_one h.center_inside.1).mpr hr)

lemma tilt_gain (h : Saddle S M) (hd : 0 < defect S) (hr : 0 < r) (hu : r < S.U) :
    0 ≤ (gain S (central S) - gain S r) * tilt S r := by
  rcases le_total (central S) r with hh|hh
  · exact mul_nonneg (sub_nonneg.mpr (gain_anti h hd h.center_inside ⟨hr,hu⟩ hh)) (tilt_pos h hh)
  exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr
    (gain_anti h hd ⟨hr,hu⟩ h.center_inside hh)) (tilt_neg h hh)

lemma cut_tilt_large (h : Saddle S M) (hη : 0 < η) (hr : central S ≤ r) :
    1/8 ≤ 1/4 - 3*side S r*cut η r := by
  have hl := h.central_pos.trans hr
  have hc := cut_small hη hl
  have hs : side S r ≤ 1 := sub_le_self _ (div_pos (zero_lt_one.trans_le hl) h.pos).le
  have hn := (cut_mem η (zero_lt_one.trans_le hl)).1
  linarith [mul_le_of_le_one_left hn.le hs]

lemma cut_tilt_mid (h : Saddle S M) (hη : 0 < η) (hr : 0 < r) (hu : r < S.U) :
    -(1/4) ≤ (1/4 - 3*side S r*cut η r)*tilt S r := by
  rcases le_total (central S) r with hh|hh
  · exact (show -(1/4:ℝ) ≤ 0 by norm_num).trans (mul_nonneg
      (by linarith [cut_tilt_large h hη hh]) (tilt_pos h hh))
  have ht : -1 ≤ tilt S r := by
    unfold tilt
    linarith [div_pos hr h.center_inside.1]
  have hc : 1/4 - 3*side S r*cut η r ≤ 1/4 :=
    sub_le_self _ (mul_pos (mul_pos (by norm_num) (side_pos h hu)) (cut_mem η hr).1).le
  linarith [mul_le_mul_of_nonpos_right hc (tilt_neg h hh)]

end CrossZero.Power.Upper
