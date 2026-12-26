module

public import CrossZero.PositiveMass

@[expose] public section

/-! The ratio of the first moment to the mass becomes large, uniformly
up to and including the finite saddle. -/
noncomputable section
open Set Filter Topology Real
namespace CrossZero.Power.Positive

variable {t S Q r K D : ℝ}

lemma Z_near (h : small t) (hp : 0 < Q) (hr : Q/128 ≤ r) : Z t r ≤ 2*Z t Q := by
  have ha : (128:ℝ)^t ≤ 2 := by
    rw [show (128:ℝ) = 2^(7:ℕ) by norm_num,← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
    simpa using Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 2 by norm_num)
      (show (↑(7:ℕ):ℝ)*t ≤ 1 by norm_num; linarith [h.2])
  refine (Z_anti h (by positivity : 0 < Q/128) hr).trans ?_
  rw [Z,Real.div_rpow hp.le (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 128),
    div_inv_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right ha (Z_pos t hp).le

lemma width_above (h : small t) (hq : Large t Q) (hu : Q ≤ S)
    (hr : r ∈ Icc (Q/128) (Q/64)) : √Q/4 ≤ width (data t S) (pot t S Q) r := by
  have hp := hq.pos h
  have hw := Z_pos t hp
  have hs := (hq.mono hu).one h
  have hr' : 0 < r := by linarith [hr.1]
  have hn := Z_near h hp hr.1
  have he : scale t r ≤ scale t Q / 32 := by
    unfold scale
    linarith [mul_le_mul hn hr.2 hr'.le (by positivity)]
  have h₁ := pot_upper h hs ((hq.threshold h).trans hr.1)
  have h₂ := pot_lower h hs hp hu
  have h₃ := scale_pos t hp
  have h₄ : 0 < 2*(pot t S Q-pot t S r) := by linarith
  change √Q/4 ≤ √(2*(pot t S Q-pot t S r)/Z t r)
  apply (Real.le_sqrt (by positivity) (div_pos h₄ (Z_pos t hr')).le).mpr
  rw [div_pow,Real.sq_sqrt hp.le,le_div_iff₀ (Z_pos t hr')]
  have h₅ : Q*Z t r ≤ 2*scale t Q := by
    unfold scale
    linarith [mul_le_mul_of_nonneg_left hn hp.le]
  linarith

theorem first_lower (h : small t) (hq : Large t Q) (hu : Q ≤ S) :
    scale t Q * √Q/512 ≤ first (data t S) Q := by
  have hs := hq.mono hu
  have hp := hq.pos h
  have hl : floorQ t S ≤ Q/128 := by linarith [floor_lt h hs,hq.high h]
  rw [show scale t Q * √Q/512 = (Q/64-Q/128)*(Z t Q*(√Q/4)) by unfold scale; ring]
  refine moment_lower_on (floor_pos t (hs.pos h)) hl (by linarith)
    (show Q/64 ≤ S by linarith) continuousOn_id (fun _ hr => hr.le) ?_
  intro r hr
  have hr' : 0 < r := by linarith [hr.1]
  rw [density,id_eq,mul_right_comm, mul_div_cancel_right₀ _ hr'.ne']
  exact mul_le_mul (Z_anti h hr' (by linarith [hr.2])) (width_above h hq hu hr)
    (by positivity) (Z_pos t hr').le

theorem first_dominates (h : small t) (hq : Large t Q) (hu : Q ≤ S)
    (hK : 0 ≤ K) (hk : 8192*K/t < √Q) :
    K * mass (data t S) Q < first (data t S) Q := by
  refine (mul_le_mul_of_nonneg_left (mass_upper h hq hu) hK).trans_lt
    (lt_of_lt_of_le ?_ (first_lower h hq hu))
  rw [show K*(16*scale t Q/t) = scale t Q/512*(8192*K/t) by ring,
    show scale t Q*√Q/512 = scale t Q/512*√Q by ring]
  exact mul_lt_mul_of_pos_left hk (by have := scale_pos t (hq.pos h); positivity)

lemma J_neg (h : small t) (hq : Large t Q) (hu : Q < S) (hk : Q < K) (hd : 0 ≤ D) :
    J (data t S) K D Q < 0 := by
  have hs := hq.mono hu.le
  have hi := inverse_nonneg (S := data t S) (floor_pos _ (hs.pos h)) (floor_span h hs) Q
  have hm : 0 < mass (data t S) Q := positive_mass (band h hq hu)
  rw [J_eq (floor_pos t (hs.pos h)) (hs.pos h)]
  linarith [first_upper h hq hu.le,mul_lt_mul_of_pos_right hk hm,mul_nonneg hd hi]

lemma J_pos (h : small t) (hq : Large t Q) (hu : Q < S) (hK : 0 ≤ K)
    (hk : 8192*(K+1)/t < √Q) (hd : D ≤ floorQ t Q) :
    0 < J (data t S) K D Q := by
  have hs := hq.mono hu.le
  have hp := floor_pos t (hq.pos h)
  have hi := inverse_nonneg (S := data t S) (floor_pos _ (hs.pos h)) (floor_span h hs) Q
  have he := mul_le_mul_of_nonneg_left (inverse_upper h hq hu.le) hp.le
  rw [← mul_assoc,mul_one_div,div_self hp.ne',one_mul] at he
  rw [J_eq (floor_pos t (hs.pos h)) (hs.pos h)]
  linarith [first_dominates h hq hu.le (by linarith : 0 ≤ K+1) hk,
    mul_le_mul_of_nonneg_right hd hi]

end CrossZero.Power.Positive
