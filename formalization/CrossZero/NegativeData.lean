module

public import CrossZero.PowerOval

@[expose] public section

/-! Fixed B=-d/2 with d positive. The last reversible level has
height (1+d)/d and energy zero. -/
noncomputable section
open Set Filter Topology Real
namespace CrossZero.Power.Negative

def small (d : ℝ) : Prop := 0 < d ∧ d ≤ 1/32
def top (d : ℝ) := (1+d)/d
def rad (d : ℝ) := (√(d/2))⁻¹
def arc (d x : ℝ) := (1+d)*(1-d/2*x^2)/d
def data (d l : ℝ) : Data := ⟨d,0,l,top d⟩
def pot (d : ℝ) := V (data d 0)
def en (d : ℝ) := E (data d 0)

variable {d l r Q : ℝ}

lemma top_large (h : small d) : 32 < top d := (lt_div_iff₀ h.1).mpr (by linarith [h.2])

lemma rad_pos (h : small d) : 0 < rad d := by unfold rad; have := h.1; positivity

lemma rad_sq (h : small d) : rad d ^ 2 = 2/d := by
  rw [rad,inv_pow,Real.sq_sqrt (half_pos h.1).le,inv_div]

lemma arc_eq (h : small d) (x : ℝ) :
    arc d x = top d - (1+d)*x^2/2 := by
  have := h.1
  unfold arc top
  field_simp

lemma arc_le (h : small d) (x : ℝ) : arc d x ≤ top d := by
  rw [arc_eq h]
  exact sub_le_self _ (by have := h.1; positivity)

lemma arc_pos (h : small d) {x : ℝ} : 0 < arc d x ↔ |x| < rad d := by
  have hp : 0 < 1+d := by linarith [h.1]
  rw [← sq_lt_sq₀ (abs_nonneg x) (rad_pos h).le,sq_abs,rad_sq h,lt_div_iff₀ h.1,
    arc,div_pos_iff_of_pos_right h.1,mul_pos_iff_of_pos_left hp]
  constructor <;> intro hx <;> nlinarith

lemma poly_eq (d l r : ℝ) : poly (data d l) r = -1/d + r/(1+d) := by
  simp [poly,data]

lemma pot_eq (h : small d) (r : ℝ) : pot d r = r^d * (-1/d+r/(1+d)) := by
  rw [pot,V,ite_eq_right (show (data d 0).d ≠ 0 from h.1.ne'),poly_eq]; rfl

lemma en_eq (h : small d) (z : Plane) :
    en d z = q z ^ d * ((q z-arc d z.1)/(1+d)) := by
  have hd := h.1
  have hp : 0 < 1+d := by linarith
  unfold en E V
  rw [ite_eq_right (show (data d 0).d ≠ 0 from h.1.ne'),poly_eq,arc_eq h,top]
  change q z ^ d * _ + q z ^ d * _ = _
  field_simp
  ring

lemma pot_neg (h : small d) (hr : 0 < r) (hu : r < top d) : pot d r < 0 := by
  have hp : 0 < 1+d := by linarith [h.1]
  rw [pot_eq h]
  refine mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hr _) ?_
  rw [neg_div,add_comm,← sub_eq_add_neg, sub_neg]
  exact (div_lt_div_iff₀ hp h.1).mpr (by linarith [(lt_div_iff₀ h.1).mp hu])

lemma pot_bottom (h : small d) : pot d 0 = 0 := by rw [pot_eq h,Real.zero_rpow h.1.ne',zero_mul]

lemma pot_top (h : small d) : pot d (top d) = 0 := by
  have hd := h.1
  have hp : 0 < 1+d := by linarith
  rw [pot_eq h,top]
  field_simp
  ring

lemma pot_cont (h : small d) : Continuous (pot d) := by
  simp only [funext (pot_eq h)]
  exact (Real.continuous_rpow_const h.1.le).mul (continuous_const.add
    (continuous_id.div_const _))

lemma en_cont (h : small d) : Continuous (en d) := by
  simp only [funext (en_eq h)]
  exact ((Real.continuous_rpow_const h.1.le).comp continuous_q).mul
    (by unfold arc; fun_prop)

lemma pot_last (h : small d) : Tendsto (pot d) (𝓝[<] (top d)) (𝓝 0) := by
  simpa only [pot_top h] using ((pot_cont h).continuousWithinAt (s := Iio (top d))
    (x := top d)).tendsto

lemma basic (h : small d) (hl : l ∈ Ioo (0:ℝ) (1/2)) : Basic (data d l) := by
  refine ⟨show -1 < d by linarith [h.1],le_rfl,hl.1,hl.2,?_⟩
  intro r hr
  simp only [force,data,zero_mul,add_zero]
  linarith [hr.1]

lemma middle (h : small d) (hr : r ∈ Icc (1/2:ℝ) 4) :
    pot d r + 8*r^d ≤ -1 := by
  have hp : 0 < r := by linarith [hr.1]
  have h₀ : 1/2 ≤ r ^ d := by
    have hr' := Real.rpow_le_rpow (show (0:ℝ) ≤ 1/2 by norm_num) hr.1 h.1.le
    refine le_trans ?_ hr'
    simpa using Real.rpow_le_rpow_of_exponent_ge
      (show (0:ℝ) < 1/2 by norm_num) (by norm_num : (1:ℝ)/2 ≤ 1) (show d ≤ 1 by linarith [h.2])
  have h₁ : 32 ≤ 1/d := (le_div_iff₀ h.1).mpr (by linarith [h.2])
  have h₂ : r/(1+d) ≤ 4 := (div_le_iff₀ (by linarith [h.1] : 0 < 1+d)).mpr
    (by linarith [h.1,hr.2])
  rw [pot_eq h,neg_div]
  nlinarith [mul_le_mul_of_nonneg_left (show -(1/d)+r/(1+d) ≤ -28 by linarith)
    (Real.rpow_pos_of_pos hp d).le]

lemma band (h : small d) (hl : l ∈ Ioo (0:ℝ) (1/2))
    (hQ : Q ∈ Ioo 4 (top d)) (he : -1 < pot d Q) (hf : pot d Q < pot d l) :
    Band (data d l) Q :=
  ⟨basic h hl,hQ.1,hQ.2,hf,fun _ hr => (middle h hr).trans_lt he⟩

lemma eventually_band (h : small d) :
    ∀ᶠ Q in 𝓝[<] (top d), ∀ᶠ l in 𝓝[>] (0:ℝ), Band (data d l) Q := by
  filter_upwards [Ioo_mem_nhdsLT (show 4 < top d by linarith [top_large h]),
    (pot_last h).eventually (lt_mem_nhds (show (-1:ℝ) < 0 by norm_num))] with Q hQ he
  have hn := pot_neg h (by linarith [hQ.1]) hQ.2
  have hc : Tendsto (pot d) (𝓝[>] 0) (𝓝 0) := by
    simpa only [pot_bottom h] using ((pot_cont h).continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1/2 by norm_num),hc.eventually
    (lt_mem_nhds hn)] with l hl hf
  exact band h hl hQ he hf

end CrossZero.Power.Negative
