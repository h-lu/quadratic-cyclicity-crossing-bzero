module

public import CrossZero.NegativePrimitive
public import CrossZero.PowerEstimate

@[expose] public section

/-! Bounds independent of the lower strip cutoff. -/
noncomputable section
open Set Filter Topology Real MeasureTheory
namespace CrossZero.Power.Negative

variable {d l Q r : ℝ}

lemma top_pos (h : small d) : 0 < top d := by linarith [top_large h]

lemma band_le (h : small d) (hb : Band (data d l) Q) : l ≤ top d := by
  have : l < 1/2 := hb.basic.lt
  linarith [top_large h]

lemma width_le (h : small d) (hb : Band (data d l) Q) (hr : 0 < r) :
    width (data d l) (pot d Q) r ≤ rad d := by
  rw [width_eq h hr,Real.sqrt_le_iff,rad_sq h]
  have he := pot_neg h hb.pos hb.upper
  refine ⟨(rad_pos h).le,?_⟩
  rw [neg_div,show (2:ℝ)/d = 2*(1/d) by ring]
  linarith [div_nonpos_of_nonpos_of_nonneg he.le (Real.rpow_pos_of_pos hr d).le,
    div_pos hr (show 0 < 1+d by linarith [h.1])]

lemma width_mid (hb : Band (data d l) Q) (hr : r ∈ Icc (1:ℝ) 2) :
    4 < width (data d l) (pot d Q) r := by
  have hp : 0 < r := by linarith [hr.1]
  have hw := W_pos (data d l) hp
  have hm := hb.middle (show 1/2 ≤ r by linarith [hr.1]) (by linarith [hr.2])
  rw [width,Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 4),lt_div_iff₀ hw]
  change 4^2*W (data d l) r < 2*(V (data d l) Q - V (data d l) r)
  linarith

lemma tail_lower (h : small d) (hb : Band (data d l) Q) : 1 ≤ tail d l Q := by
  have hl : 0 < l := hb.basic.lp
  have ht : l ≤ 1 := by have : l < 1/2 := hb.basic.lt; linarith
  have hu : 2 ≤ top d := by linarith [top_large h]
  rw [show (1:ℝ) = (2-1)*1 by norm_num]
  refine piece_lower ht (by norm_num) hu (kernel_int d _ hl (top_pos h)) ?_ ?_
  · intro r hr
    exact div_nonneg (width_nonneg _ _ _) (hl.trans_le hr.1).le
  intro r hr
  have hp : 0 < r := by linarith [hr.1]
  exact (le_div_iff₀ hp).mpr (show 1*r ≤ width (data d l) (pot d Q) r by
    linarith [width_mid hb hr,hr.2])

lemma mass_lower (h : small d) (hb : Band (data d l) Q) : 1 ≤ mass (data d l) Q := by
  have ht : l ≤ 1 := by have : l < 1/2 := hb.basic.lt; linarith
  have hu : 2 ≤ top d := by linarith [top_large h]
  rw [show (1:ℝ) = (2-1)*1 by norm_num]
  refine moment_lower_on hb.basic.lp ht (by norm_num) hu continuousOn_const
    (fun _ _ => zero_le_one) ?_
  intro r hr
  have hp : 0 < r := by linarith [hr.1]
  have hw : 1 ≤ W (data d l) r := Real.one_le_rpow hr.1 h.1.le
  rw [density,mul_one,le_div_iff₀ hp]
  have he : 4 < width (data d l) (V (data d l) Q) r := width_mid hb hr
  nlinarith [hr.2]

def massMax (d : ℝ) := rad d * ((top d)^d/d)
def tailMax (d : ℝ) := rad d * ((top d)^(d/2)/(d/2))

lemma mass_upper (h : small d) (hb : Band (data d l) Q) :
    mass (data d l) Q ≤ massMax d := by
  refine majorant_pos (show 0 < l from hb.basic.lp) (band_le h hb) h.1 (rad_pos h).le
    (density_integrable (data d l) _ continuousOn_const hb.basic.lp (top_pos h)) ?_
  intro r hr
  have hp := (show 0 < l from hb.basic.lp).trans_le hr.1
  rw [density,mul_one,← mul_div_assoc,mul_comm (rad d)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (width_le h hb hp)
    (W_pos (data d l) hp).le) hp.le

lemma weight_bound (h : small d) (hr : 0 < r) (hv : pot d r < pot d Q) :
    d * (-pot d Q) ≤ r^d := by
  have hd := h.1
  rw [pot_eq h r,neg_div] at hv
  have hc := mul_nonneg (Real.rpow_pos_of_pos hr d).le
    (div_pos hr (show 0 < 1+d by linarith)).le
  have he : -pot d Q ≤ r^d/d := by
    rw [show r^d/d = r^d*(1/d) by ring]
    linarith
  rw [mul_comm]
  exact (le_div_iff₀ hd).mp he

theorem tail_upper (h : small d) (hb : Band (data d l) Q) :
    d*(-pot d Q)*tail d l Q ≤ √(d*(-pot d Q)) * tailMax d := by
  have hl : 0 < l := hb.basic.lp
  have he := mul_pos h.1 (neg_pos.mpr (pot_neg h hb.pos hb.upper))
  rw [tail,← intervalIntegral.integral_const_mul,tailMax,← mul_assoc]
  refine majorant_pos hl (band_le h hb) (half_pos h.1)
    (mul_nonneg (sqrt_nonneg _) (rad_pos h).le)
    ((kernel_int d _ hl (top_pos h)).const_mul _) ?_
  intro r hr
  have hp := hl.trans_le hr.1
  rw [kernel,← mul_div_assoc,← mul_div_assoc]
  by_cases ha : pot d r < pot d Q
  · have hs := Real.sqrt_le_sqrt (weight_bound h hp ha)
    rw [half_power hp] at hs
    refine div_le_div_of_nonneg_right ?_ hp.le
    change d * -pot d Q * width (data d l) (pot d Q) r ≤ _
    calc
      _ ≤ (√(d*(-pot d Q))*r^(d/2))*rad d := mul_le_mul
        (by simpa only [← sq,Real.sq_sqrt he.le] using
          mul_le_mul_of_nonneg_left hs (sqrt_nonneg (d*(-pot d Q))))
        (width_le h hb hp) (width_nonneg _ _ _) (by positivity)
      _ = _ := by ring
  rw [width_zero hp (show pot d Q ≤ V (data d 0) r from le_of_not_gt ha),mul_zero,zero_div]
  have := rad_pos h
  positivity

end CrossZero.Power.Negative
