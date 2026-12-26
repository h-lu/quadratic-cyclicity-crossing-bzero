module

public import CrossZero.PowerEstimate
public import CrossZero.FourSigns

@[expose] public section

/-! Positive slices B=t/2. For a prescribed large upper saddle S the
quadratic q² coefficient is (S-1)/S². The strip cutoff is explicit. -/
noncomputable section
open Set Filter Topology Real
namespace CrossZero.Power.Positive

def small (t : ℝ) : Prop := 0 < t ∧ t ≤ 1/32
def Large (t Q : ℝ) : Prop := (128/t)^2 ≤ Q
def Z (t r : ℝ) := r ^ (-t)
def scale (t Q : ℝ) := Z t Q * Q
def floorQ (t S : ℝ) := (4*scale t S) ^ (-1/t)
def data (t S : ℝ) : Data := ⟨-t,Melnikov.c S,floorQ t S,S⟩
def pot (t S : ℝ) := V (data t S)
def shape (t S : ℝ) := poly (data t S)
def force (S r : ℝ) := Melnikov.force S r

variable {t S Q r : ℝ}

lemma Z_pos (t : ℝ) (hr : 0 < r) : 0 < Z t r := Real.rpow_pos_of_pos hr _
lemma Z_anti (h : small t) (hr : 0 < r) (hu : r ≤ Q) : Z t Q ≤ Z t r :=
  Real.rpow_le_rpow_of_nonpos hr hu (neg_nonpos.mpr h.1.le)
lemma Z_one (t : ℝ) : Z t 1 = 1 := Real.one_rpow _
lemma Z_le (h : small t) (hr : 1 ≤ r) : Z t r ≤ 1 := (Z_anti h one_pos hr).trans_eq (Z_one _)
lemma Z_ge (h : small t) (hr : 0 < r) (hu : r ≤ 1) : 1 ≤ Z t r :=
  (Z_one _).symm.trans_le (Z_anti h hr hu)

lemma scale_eq (t : ℝ) (hr : 0 < r) : scale t r = r ^ (1-t) := by
  rw [scale,Z,sub_eq_neg_add,Real.rpow_add hr,Real.rpow_one]

lemma scale_pos (t : ℝ) (hr : 0 < r) : 0 < scale t r := mul_pos (Z_pos _ hr) hr

lemma scale_le (h : small t) (hr : 1 ≤ r) : scale t r ≤ r :=
  mul_le_of_le_one_left (zero_le_one.trans hr) (Z_le h hr)

lemma scale_ge (h : small t) (hr : 1 ≤ r) : √r ≤ scale t r := by
  rw [scale_eq t (zero_lt_one.trans_le hr),Real.sqrt_eq_rpow]
  exact Real.rpow_le_rpow_of_exponent_le hr (by linarith [h.2])

lemma scale_mono (h : small t) (hr : 0 < r) (hu : r ≤ Q) : scale t r ≤ scale t Q := by
  rw [scale_eq t hr,scale_eq t (hr.trans_le hu)]
  exact Real.rpow_le_rpow hr.le hu (by linarith [h.2])

lemma small.huge (h : small t) : 4096 ≤ 128/t := (le_div_iff₀ h.1).mpr (by linarith [h.2])

lemma Large.mono (hq : Large t Q) (hu : Q ≤ S) : Large t S := le_trans hq hu
lemma Large.big (hq : Large t Q) (h : small t) : 128/t ≤ Q := by
  unfold Large at hq
  nlinarith [h.huge]
lemma Large.high (hq : Large t Q) (h : small t) : 4096 ≤ Q := h.huge.trans (hq.big h)
lemma Large.pos (hq : Large t Q) (h : small t) : 0 < Q := by linarith [hq.high h]
lemma Large.one (hq : Large t Q) (h : small t) : 1 < Q := by linarith [hq.high h]
lemma Large.sqrt (hq : Large t Q) (h : small t) : 128/t ≤ √Q :=
  (Real.le_sqrt (by linarith [h.huge]) (hq.pos h).le).mpr hq
lemma Large.scale (hq : Large t Q) (h : small t) : 128/t ≤ scale t Q :=
  (hq.sqrt h).trans (scale_ge h (hq.one h).le)

lemma floor_pos (t : ℝ) (hp : 0 < Q) : 0 < floorQ t Q :=
  Real.rpow_pos_of_pos (mul_pos (by norm_num) (scale_pos _ hp)) _

lemma floor_power (h : small t) (hp : 0 < Q) :
    Z t (floorQ t Q) = 4*scale t Q := by
  have := h.1
  rw [Z,floorQ,← Real.rpow_mul (mul_pos (by norm_num) (scale_pos _ hp)).le,
    show -1/t*(-t) = 1 by field_simp,Real.rpow_one]

lemma floor_le (h : small t) (hp : 0 < Q) (hu : Q ≤ S) : floorQ t S ≤ floorQ t Q := by
  exact Real.rpow_le_rpow_of_nonpos (mul_pos (by norm_num) (scale_pos t hp))
    (mul_le_mul_of_nonneg_left (scale_mono h hp hu) (by norm_num))
    (div_nonpos_of_nonpos_of_nonneg (by norm_num) h.1.le)

lemma floor_lt (h : small t) (hq : Large t Q) : floorQ t Q < 1/2 := by
  by_contra! hn
  have he := Z_anti h (show (0:ℝ)<1/2 by norm_num) hn
  have hh : Z t (1/2) ≤ 2 := by
    have hc := Real.rpow_le_rpow_of_exponent_ge (show (0:ℝ) < 1/2 by norm_num)
      (show (1:ℝ)/2 ≤ 1 by norm_num) (show (-1:ℝ) ≤ -t by linarith [h.2])
    rw [Real.rpow_neg_one] at hc
    norm_num at hc
    exact hc
  rw [floor_power h (hq.pos h)] at he
  linarith [hq.scale h,h.huge]

lemma basic (h : small t) (hs : Large t S) : Basic (data t S) := by
  refine ⟨show -1 < -t by linarith [h.2],
    (Melnikov.c_pos (hs.one h)).le,floor_pos _ (hs.pos h),floor_lt h hs,?_⟩
  intro r hr
  exact Melnikov.high_force hr.1 hr.2

lemma shape_eq (t S r : ℝ) :
    shape t S r = 1/t + r/(1-t) - Melnikov.c S*r^2/(2-t) := by
  simp [shape,poly,data,sub_eq_add_neg]

lemma pot_eq (h : small t) (S r : ℝ) : pot t S r = Z t r * shape t S r := by
  rw [pot,V,ite_eq_right (show (data t S).d ≠ 0 from neg_ne_zero.mpr h.1.ne')]
  rfl

lemma shape_lower (h : small t) (hs : 1 < S) (hr : 0 < r) (hu : r ≤ S) :
    1/t + r/3 ≤ shape t S r := by
  have hc := (mul_le_mul_of_nonneg_left hu (Melnikov.c_pos hs).le).trans (Melnikov.c_mul hs).le
  have ha : r ≤ r/(1-t) := (le_div_iff₀ (by linarith [h.2] : 0 < 1-t)).mpr
    (by nlinarith [h.1])
  have hb : Melnikov.c S*r^2/(2-t) ≤ 2*r/3 :=
    (div_le_iff₀ (by linarith [h.2] : 0 < 2-t)).mpr
      (by nlinarith [mul_le_mul_of_nonneg_right hc hr.le,h.2])
  rw [shape_eq]
  linarith

lemma shape_upper (h : small t) (hs : 1 < S) (hr : 0 < r) :
    shape t S r ≤ 1/t + 2*r := by
  have ha : r/(1-t) ≤ 2*r := (div_le_iff₀ (by linarith [h.2] : 0 < 1-t)).mpr
    (by nlinarith [h.2])
  rw [shape_eq]
  refine (sub_le_self _ ?_).trans (by linarith)
  have := Melnikov.c_pos hs
  have : 0 < 2-t := by linarith [h.2]
  positivity

end CrossZero.Power.Positive
