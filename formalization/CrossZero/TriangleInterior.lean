module

public import CrossZero.TriangleMass

@[expose] public section

/-! The drift cost at a regular turn, and a lower bound for the width
on both of the test intervals used near the two vertices. -/
noncomputable section
open Set Filter Topology Real MeasureTheory
namespace CrossZero.Power.Upper.Triangle

variable {S : Data} {M Q r t L R K D : ℝ}

def allowance (U Q : ℝ) := ((1-Q/U)^2/2) ^ U

lemma allowance_mem {U : ℝ} (hq : 0 < Q) (hu : Q < U) :
    allowance U Q ∈ Ioc (0:ℝ) 1 := by
  have hp := hq.trans hu
  have ht := sub_pos.mpr ((div_lt_one hp).mpr hu)
  have he := div_pos hq hp
  have hh : (1-Q/U)^2/2 ≤ 1 := by nlinarith
  exact ⟨Real.rpow_pos_of_pos (by positivity) _,Real.rpow_le_one (by positivity) hh hp.le⟩

lemma away_zero (h : Window S M) (hl : M ≤ Q) (hu : Q < S.U)
    (hr : 0 < r) (hr' : r ≤ S.U) (he : V S r < V S Q) :
    allowance S.U Q ≤ r := by
  have hq : 1 ≤ Q := by linarith [h.saddle.low]
  have hp := zero_lt_one.trans_le hq
  rcases le_total 1 r with hr₁|hr₁
  · exact (allowance_mem hp hu).2.trans hr₁
  have hw : W S Q * Z S Q < W S r * Z S r := by
    rw [V_eq h,V_eq h,neg_lt_neg_iff,div_lt_div_iff_of_pos_right h.pos] at he
    exact he
  have hz := (side_sq h hp hu.le).trans_le
    (le_mul_of_one_le_left (Z_pos h hp hu.le).le (W_lo h hq))
  have ht := hw.trans_le (mul_le_mul_of_nonneg_left (Z_le_two h hr hr') (W_pos S hr).le)
  have hh : side S Q ^ 2/2 ≤ W S r := by linarith
  have hy := Real.rpow_le_rpow (by positivity) hh h.saddle.pos.le
  rw [W,← Real.rpow_mul hr.le,mul_comm S.d] at hy
  exact hy.trans (Real.rpow_le_self_of_le_one hr.le hr₁ h.scale)

lemma inverse_cost (h : Window S M) (hl : M ≤ Q) (hu : Q < S.U) :
    allowance S.U Q * ((1-S.d)*inverse S Q) ≤ mass S Q := by
  have hp : 0 < Q := by linarith [h.saddle.low]
  have ht := (allowance_mem hp hu).1
  have hh : inverse S Q ≤ 1 / allowance S.U Q * mass S Q := by
    refine moment_upper h.saddle.basic.lp h.saddle.span inv_cont ?_
    intro r hr he
    exact one_div_le_one_div_of_le ht (away_zero h hl hu (h.saddle.basic.lp.trans_le hr.1) hr.2 he)
  have hn := inverse_nonneg h.saddle.basic.lp h.saddle.span Q
  have ha := (mul_le_of_le_one_left hn (show 1-S.d ≤ 1 by linarith [h.pos])).trans hh
  refine (mul_le_mul_of_nonneg_left ha ht.le).trans_eq ?_
  field_simp

lemma width_lower (h : Window S M) (hq : 0 < Q) (hu : Q ≤ S.U)
    (hr : 0 < r) (hr' : r ≤ S.U)
    (he : 2*S.U*(side S Q^2 + gap S) ≤ W S r * side S r^2) :
    side S r ≤ width S (V S Q) r := by
  have hp := h.saddle.pos
  have hd := h.pos
  have hw := W_pos S hr
  have hh := mul_le_mul (W_hi h hq hu) (Z_upper h hq hu) (Z_pos h hq hu).le hp.le
  have ha := mul_le_mul_of_nonneg_left (side_sq h hr hr').le hw.le
  have hb := mul_le_of_le_one_left (mul_nonneg hw.le (sq_nonneg (side S r))) h.saddle.slope.le
  apply Real.le_sqrt_of_sq_le
  rw [V_eq h,V_eq h,le_div_iff₀ hw]
  field_simp
  linarith

lemma side_half (h : Window S M) (hr : r ≤ S.U/2) : 1/2 ≤ side S r := by
  have he := (div_le_iff₀ h.saddle.pos).mpr (by linarith : r ≤ 1/2*S.U)
  unfold side
  linarith

lemma adjust_lower (h : Window S M) (hr : 0 < r) (hu : r ≤ S.U) :
    -8 ≤ adjust S r := by
  have ht := denom_pos h hr hu
  have hc := coef_pos h hr hu
  rw [adjust,le_div_iff₀ ht]
  rcases le_total (central S) r with he|he
  · exact (mul_nonpos_of_nonpos_of_nonneg (by norm_num) ht.le).trans
      (mul_nonneg (sub_nonneg.mpr he) hc.le)
  have hs := side_half h (by linarith [h.saddle.central_lt,h.large] : r ≤ S.U/2)
  have hb := (side_sq h hr hu).trans_le (denom_bounds h hr hu).1
  have ha := mul_le_mul_of_nonneg_right (show -2 ≤ r-central S by
    linarith [h.saddle.central_lt]) hc.le
  nlinarith [(coef_bounds h hr hu).2]

end CrossZero.Power.Upper.Triangle
