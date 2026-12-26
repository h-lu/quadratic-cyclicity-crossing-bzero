module

public import CrossZero.TripleRealize

@[expose] public section

/-! Resolving the exact cancellation of the first variation at a fixed
triangular centre. The remaining weight has a quadratic pole in the
limit and is regular on the entire interval before the limit. -/
noncomputable section
open Set Filter Topology Real MeasureTheory
namespace CrossZero.Power.Upper.Triangle

def gap (S : Data) := 2 - (S.U-2)*S.d
def coef (S : Data) (r : ℝ) := (r/S.U)*(1/(1+S.d) - (r/S.U)/(2+S.d))
def Z (S : Data) (r : ℝ) := -S.d * poly S r
def denom (S : Data) (r : ℝ) := √(Z S r) * (√(Z S r) + side S r)
def adjust (S : Data) (r : ℝ) := (r-central S) * coef S r / denom S r

structure Window (S : Data) (M : ℝ) : Prop where
  saddle : Saddle S M
  large : 8 ≤ S.U
  pos : 0 < S.d
  small : S.d ≤ 1/4
  above : 0 < gap S
  below : gap S ≤ 1

variable {S : Data} {M Q r t L R K D : ℝ}

lemma Window.scale (h : Window S M) : 1 ≤ S.U*S.d := by
  have hh := h.below
  unfold gap at hh
  linarith [h.pos]

lemma split_poly (h : Window S M) (r) :
    Z S r = side S r ^ 2 + gap S * coef S r := by
  have hp := h.pos
  have hu := h.saddle.pos
  rw [Z,poly,h.saddle.2.2.1,Melnikov.c,side,gap,coef]
  field_simp
  ring

lemma fraction (h : Window S M) (hr : 0 < r) (hu : r ≤ S.U) :
    r/S.U ∈ Ioc (0:ℝ) 1 :=
  ⟨div_pos hr h.saddle.pos,(div_le_one h.saddle.pos).mpr hu⟩

lemma coef_bounds (h : Window S M) (hr : 0 < r) (hu : r ≤ S.U) :
    (r/S.U)*(1/4) ≤ coef S r ∧ coef S r ≤ 1 := by
  obtain ⟨hp,hq⟩ := fraction h hr hu
  have hd := h.pos
  have ha : 3/4 ≤ 1/(1+S.d) := (le_div_iff₀ (by positivity)).mpr (by linarith [h.small])
  have hb : 1/(1+S.d) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hc : (r/S.U)/(2+S.d) ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hn : 0 < (r/S.U)/(2+S.d) := by positivity
  rw [coef]
  exact ⟨mul_le_mul_of_nonneg_left (by linarith) hp.le,
    (mul_le_of_le_one_right hp.le (by linarith)).trans hq⟩

lemma coef_pos (h : Window S M) (hr : 0 < r) (hu : r ≤ S.U) : 0 < coef S r :=
  (mul_pos (fraction h hr hu).1 (by norm_num : (0:ℝ)<1/4)).trans_le (coef_bounds h hr hu).1

lemma side_mem (h : Window S M) (hr : 0 < r) (hu : r ≤ S.U) : side S r ∈ Ico (0:ℝ) 1 := by
  obtain ⟨hp,hq⟩ := fraction h hr hu
  exact ⟨sub_nonneg.mpr hq,sub_lt_self _ hp⟩

lemma side_sq (h : Window S M) (hr : 0 < r) (hu : r ≤ S.U) :
    side S r ^ 2 < Z S r := by
  rw [split_poly h]
  exact lt_add_of_pos_right _ (mul_pos h.above (coef_pos h hr hu))

lemma Z_pos (h : Window S M) (hr : 0 < r) (hu : r ≤ S.U) : 0 < Z S r :=
  (sq_nonneg _).trans_lt (side_sq h hr hu)

lemma Z_upper (h : Window S M) (hr : 0 < r) (hu : r ≤ S.U) :
    Z S r ≤ side S r ^ 2 + gap S := by
  rw [split_poly h]
  exact add_le_add_right (mul_le_of_le_one_right h.above.le (coef_bounds h hr hu).2) _

lemma denom_bounds (h : Window S M) (hr : 0 < r) (hu : r ≤ S.U) :
    Z S r ≤ denom S r ∧ denom S r ≤ 2 * Z S r := by
  have hs := (side_mem h hr hu).1
  have he := sq_sqrt (Z_pos h hr hu).le
  have hn := sqrt_nonneg (Z S r)
  have hh : side S r ≤ √(Z S r) :=
    (sq_le_sq₀ hs hn).mp (by rw [he]; exact (side_sq h hr hu).le)
  unfold denom
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hh hn]

lemma denom_pos (h : Window S M) (hr : 0 < r) (hu : r ≤ S.U) :
    0 < denom S r := (Z_pos h hr hu).trans_le (denom_bounds h hr hu).1

lemma adjust_eq (h : Window S M) (hr : 0 < r) (hu : r ≤ S.U) :
    gap S * adjust S r = (r-central S) * (1 - side S r / √(Z S r)) := by
  have hs := sqrt_pos.mpr (Z_pos h hr hu)
  have ha := add_pos_of_pos_of_nonneg hs (side_mem h hr hu).1
  rw [adjust,denom]
  field_simp
  linear_combination (r-central S) * ((split_poly h r).symm.trans (sq_sqrt (Z_pos h hr hu).le).symm)

lemma V_eq (h : Window S M) (r : ℝ) : V S r = -(W S r * Z S r / S.d) := by
  have hd := h.pos
  rw [V,ite_eq_right hd.ne',Z]
  field_simp


lemma negative (h : Window S M) (hr : 0 < r) (hu : r ≤ S.U) : V S r < 0 := by
  rw [V_eq h]
  exact neg_neg_of_pos (div_pos (mul_pos (W_pos S hr) (Z_pos h hr hu)) h.pos)

end CrossZero.Power.Upper.Triangle
