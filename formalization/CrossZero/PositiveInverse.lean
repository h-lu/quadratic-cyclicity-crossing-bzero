module

public import CrossZero.PositiveFirst

@[expose] public section

/-! A lower bound on the inverse moment obtained on the explicit
subinterval [S⁻⁴,2 S⁻⁴] of the saddle level. -/
noncomputable section
open Set Filter Topology Real
namespace CrossZero.Power.Positive

variable {t S r : ℝ}

def low (S : ℝ) := 1/S^4

lemma low_pos (hp : 0 < S) : 0 < low S := by unfold low; positivity

lemma low_small (h : small t) (hs : Large t S) : 2*low S ≤ 1 := by
  have hp := hs.pos h
  have hn : 2 ≤ S^4 := by
    have hh := hs.high h
    have h₂ : 2 ≤ S^2 := by nlinarith
    nlinarith [sq_nonneg (S^2-2)]
  rw [low,← mul_div_assoc,div_le_iff₀ (by positivity : 0 < S^4)]
  linarith

lemma Z_low (hp : 0 < S) (t : ℝ) : Z t (low S) = S ^ (4*t) := by
  rw [Z,low,one_div,Real.inv_rpow (by positivity),Real.rpow_neg (by positivity),inv_inv]
  simpa only [Nat.cast_ofNat] using (Real.rpow_natCast_mul hp.le 4 t).symm

lemma low_energy (h : small t) (hs : Large t S) :
    Z t (low S)*(128/t) ≤ scale t S := by
  have hp := hs.pos h
  rw [Z_low hp,scale_eq t hp]
  refine (mul_le_mul_of_nonneg_left (hs.sqrt h) (by positivity : 0 ≤ S^(4*t))).trans ?_
  rw [Real.sqrt_eq_rpow,← Real.rpow_add hp]
  exact Real.rpow_le_rpow_of_exponent_le (hs.one h).le (by linarith [h.2])

lemma floor_low (h : small t) (hs : Large t S) : floorQ t S ≤ low S := by
  by_contra! hn
  have hw := Z_pos t (low_pos (hs.pos h))
  have he := Z_anti h (low_pos (hs.pos h)) hn.le
  rw [floor_power h (hs.pos h)] at he
  nlinarith [low_energy h hs,h.huge]

lemma width_low (h : small t) (hs : Large t S) (hr : r ∈ Icc (low S) (2*low S)) :
    1 ≤ width (data t S) (pot t S S) r := by
  have hp := (low_pos (hs.pos h)).trans_le hr.1
  have hu := hr.2.trans (low_small h hs)
  have hw := Z_pos t hp
  have hb : shape t S r + 1 ≤ 2*(1/t) := by
    linarith [shape_upper h (hs.one h) hp,inv_large h]
  have he : pot t S r + Z t r ≤ scale t S/64 := by
    have hl := low_energy h hs
    rw [show (128:ℝ)/t = 64*(2*(1/t)) by ring] at hl
    rw [show pot t S r + Z t r = Z t r * (shape t S r+1) by rw [pot_eq h]; ring]
    refine (mul_le_mul_of_nonneg_left hb hw.le).trans ?_
    linarith [mul_le_mul_of_nonneg_right (Z_anti h (low_pos (hs.pos h)) hr.1)
      (by linarith [inv_large h] : 0 ≤ 2*(1/t))]
  have hh := pot_lower h (hs.one h) (hs.pos h) le_rfl
  change 1 ≤ √(2*(pot t S S-pot t S r)/Z t r)
  refine (Real.le_sqrt zero_le_one (div_nonneg (by linarith [scale_pos t (hs.pos h)]) hw.le)).mpr ?_
  rw [le_div_iff₀ hw]
  linarith [scale_pos t (hs.pos h)]

theorem inverse_saddle (h : small t) (hs : Large t S) :
    S^4/4 ≤ inverse (data t S) S := by
  have hp := hs.pos h
  have hu := low_pos hp
  rw [show S^4/4 = (2*low S-low S)*(1/(2*low S)^2) by
    unfold low; field_simp; ring]
  refine moment_lower_on (floor_pos t hp) (floor_low h hs) (by linarith)
    ((low_small h hs).trans (hs.one h).le) inv_cont (fun _ h => (one_div_pos.mpr h).le) ?_
  intro r hr
  have hp' := hu.trans_le hr.1
  have hz : 1 ≤ W (data t S) r := Z_ge h hp' (hr.2.trans (low_small h hs))
  have hw := width_low h hs hr
  rw [density]
  calc
    _ ≤ 1/r^2 := one_div_le_one_div_of_le (sq_pos_of_pos hp') (pow_le_pow_left₀ hp'.le hr.2 2)
    _ = (1:ℝ)*(1/r)*1/r := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul
      (mul_le_mul_of_nonneg_right hz (by positivity)) hw zero_le_one
        (mul_nonneg (zero_le_one.trans hz) (by positivity))) hp'.le

end CrossZero.Power.Positive
