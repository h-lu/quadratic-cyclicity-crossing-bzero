module

public import CrossZero.PositiveSheet

@[expose] public section

/-! Cancellation of an exact differential. This makes the contribution
near the moving lower tip nonnegative, with no asymptotic expansion. -/
noncomputable section
open Set Filter Topology Real MeasureTheory
namespace CrossZero.Power.Positive

variable {t S K D Q C r : ℝ}

def coef (t S K D C r : ℝ) :=
  (√(Z t r)*weight K D r + C*Z t r*force S r)/r

lemma coef_cont (t S K D C : ℝ) : ContinuousOn (coef t S K D C) (Ioi 0) := by
  have hz : ContinuousOn (Z t) (Ioi 0) := fun r hr =>
    (Real.continuousAt_rpow_const r (-t) (.inl (ne_of_gt hr))).continuousWithinAt
  exact ((hz.sqrt.mul (weight_cont K D)).add
    ((continuousOn_const.mul hz).mul (Melnikov.force_cont S).continuousOn)).div
      continuousOn_id (fun _ hr => ne_of_gt hr)

lemma density_sheet (hr : 0 < r) (t S e : ℝ) (w : ℝ → ℝ) :
    density (data t S) e w r = √(Z t r)*w r*sheet t S e r/r := by
  have hp := Z_pos t hr
  change Z t r * w r * √(2*(e-pot t S r)/Z t r)/r = _
  by_cases he : pot t S r ≤ e
  · rw [Real.sqrt_div (by linarith : 0 ≤ 2*(e-pot t S r))]
    have := Real.sqrt_pos.mpr hp
    unfold sheet
    field_simp
    rw [Real.sq_sqrt hp.le]
    ring
  rw [Real.sqrt_eq_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (show 2*(e-pot t S r) ≤ 0 by linarith) hp.le),sheet,
    Real.sqrt_eq_zero_of_nonpos (by linarith : 2*(e-pot t S r) ≤ 0)]
  simp

lemma primitive_deriv (h : small t) (hs : Large t S) (hr : 0 < r) (e : ℝ) :
    HasDerivAt (fun x => Melnikov.cubic (2*(e-pot t S x))/3)
      (Z t r * force S r * sheet t S e r /r) r := by
  have hd := ((V_deriv (basic h hs) hr).const_sub e).const_mul 2
  refine (((Melnikov.cubic_deriv _).comp r hd).div_const 3).congr_deriv ?_
  change 3/2 * sheet t S e r * (2 * -(-Z t r * force S r / r)) /3 = _
  ring

lemma integral_zero (h : small t) (hq : Large t Q) (hu : Q ≤ S) :
    (∫ r in floorQ t S..S, Z t r * force S r * sheet t S (pot t S Q) r/r) = 0 := by
  have hs := hq.mono hu
  have hl := floor_pos t (hs.pos h)
  have he := floor_span h hs
  have hc : ContinuousOn (fun r => Z t r * force S r * sheet t S (pot t S Q) r/r)
      (uIcc (floorQ t S) S) := by
    rw [uIcc_of_le he]
    intro r hr
    have hp := hl.trans_le hr.1
    have hz : ContinuousAt (Z t) r := Real.continuousAt_rpow_const _ _ (.inl hp.ne')
    exact (((hz.mul (Melnikov.force_cont S).continuousAt).mul
      (sheet_continuous hp t S (pot t S Q))).div continuousAt_id hp.ne').continuousWithinAt
  have hv : pot t S Q ≤ pot t S S := (V_strictMono (basic h hs)).monotoneOn
    ⟨by linarith [hq.high h],hu⟩ ⟨by linarith [hs.high h],le_rfl⟩ hu
  have hf := hv.trans_lt (pot_floor h hs le_rfl)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r hr => primitive_deriv h hs
    (hl.trans_le (show r ∈ Icc (floorQ t S) S from (uIcc_of_le he) ▸ hr).1) _) hc.intervalIntegrable]
  simp only [Melnikov.cubic,Real.sqrt_eq_zero_of_nonpos
    (show 2*(pot t S Q-pot t S S) ≤ 0 by linarith),Real.sqrt_eq_zero_of_nonpos
    (show 2*(pot t S Q-pot t S (floorQ t S)) ≤ 0 by linarith),mul_zero,zero_div,sub_zero]

lemma coef_integrable (t S K D C e : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun r => coef t S K D C r * sheet t S e r) volume a b := by
  refine ContinuousOn.intervalIntegrable ?_
  intro r hr
  have hp : 0 < r := (lt_min ha hb).trans_le hr.1
  exact (((coef_cont _ _ _ _ _).continuousAt (Ioi_mem_nhds hp)).mul
    (sheet_continuous hp _ _ _)).continuousWithinAt

lemma J_adjusted (h : small t) (hq : Large t Q) (hu : Q ≤ S) (K D C : ℝ) :
    J (data t S) K D Q =
      ∫ r in floorQ t S..S, coef t S K D C r * sheet t S (pot t S Q) r := by
  have hs := hq.mono hu
  have hp := hs.pos h
  have hl := floor_pos t hp
  have hh := floor_span h hs
  have hi := coef_integrable t S K D C (pot t S Q) hl hp
  have hd := density_integrable (data t S) (pot t S Q) (weight_cont K D) hl hp
  have he : (∫ r in floorQ t S..S, coef t S K D C r * sheet t S (pot t S Q) r) -
      J (data t S) K D Q = C *
      (∫ r in floorQ t S..S, Z t r * force S r * sheet t S (pot t S Q) r/r) := by
    change _ - (∫ r in floorQ t S..S, density (data t S) (pot t S Q) (weight K D) r) = _
    rw [← intervalIntegral.integral_sub hi hd,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hh]
    intro r hr
    dsimp only
    rw [density_sheet (hl.trans_le hr.1),coef]
    ring
  rwa [integral_zero h hq hu,mul_zero,sub_eq_zero,eq_comm] at he

lemma J_difference (h : small t) (hq : Large t Q) (hu : Q < S) (K D C : ℝ) :
    J (data t S) K D S - J (data t S) K D Q =
    ∫ r in floorQ t S..S, coef t S K D C r * diff t S Q r := by
  have hs := hq.mono hu.le
  have hp := hs.pos h
  have hl := floor_pos t hp
  rw [J_adjusted h hs le_rfl K D C,J_adjusted h hq hu.le K D C,
    ← intervalIntegral.integral_sub (coef_integrable _ _ _ _ _ _ hl hp)
      (coef_integrable _ _ _ _ _ _ hl hp)]
  apply intervalIntegral.integral_congr
  intro r _
  unfold diff
  ring

end CrossZero.Power.Positive
