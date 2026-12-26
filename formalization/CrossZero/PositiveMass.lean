module

public import CrossZero.PositiveBand

@[expose] public section

/-! A mass estimate uniform in the saddle height. The effective
lower cutoff depends only on the test height Q. -/
noncomputable section
open Set Filter Topology Real MeasureTheory
namespace CrossZero.Power.Positive

variable {t S Q r : ℝ}

lemma floor_span (h : small t) (hs : Large t S) : floorQ t S ≤ S := by
  linarith [floor_lt h hs,hs.one h]

lemma mass_trim (h : small t) (hq : Large t Q) (hu : Q ≤ S) :
    mass (data t S) Q =
      ∫ r in floorQ t Q..S, density (data t S) (pot t S Q) (fun _ => 1) r := by
  have hs := hq.mono hu
  have hl := floor_le h (hq.pos h) hu
  have h₁ := floor_pos t (hs.pos h)
  have h₂ := floor_pos t (hq.pos h)
  have hf := density_integrable (data t S) (pot t S Q) continuousOn_const h₁ h₂ (w := fun _ => 1)
  have hg := density_integrable (data t S) (pot t S Q) continuousOn_const h₂ (hs.pos h)
    (w := fun _ => 1)
  have he := intervalIntegral.integral_add_adjacent_intervals hf hg
  have hz : ∀ r ∈ uIcc (floorQ t S) (floorQ t Q),
      density (data t S) (pot t S Q) (fun _ => 1) r = 0 := by
    rw [uIcc_of_le hl]
    intro r hr
    rw [density,width_off_low h hq hu (h₁.trans_le hr.1) hr.2,mul_zero,zero_div]
  rw [intervalIntegral.integral_congr hz,intervalIntegral.integral_zero,zero_add] at he
  exact he.symm

lemma density_upper (h : small t) (hq : Large t Q) (hu : Q ≤ S) (hr : 0 < r) (hr' : r ≤ S) :
    density (data t S) (pot t S Q) (fun _ => 1) r ≤ 2*√(4*scale t Q) * (r^(-t/2)/r) := by
  have hs := (hq.mono hu).one h
  have hp := scale_pos t (hq.pos h)
  have hw : 0 < Z t r := Z_pos t hr
  have he : 2*(pot t S Q-pot t S r) ≤ 4*(4*scale t Q) := by
    linarith [pot_pos h hs hr hr',hq.energy_upper h hs]
  have h' := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right he hw.le)
  rw [Real.sqrt_div (by positivity : 0 ≤ 4*(4*scale t Q)),Real.sqrt_mul
    (by norm_num : (0:ℝ) ≤ 4),show √(4:ℝ) = 2 by norm_num] at h'
  rw [density,mul_one,← mul_div_assoc]
  change Z t r * width (data t S) (pot t S Q) r / r ≤ _
  have hs' := Real.sqrt_pos.mpr hw
  have hh : r^(-t/2) = √(Z t r) := (half_power hr (-t)).symm
  rw [hh]
  refine div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left h' hw.le).trans_eq ?_) hr.le
  rw [← mul_div_assoc,div_eq_iff hs'.ne']
  nlinarith only [congrArg (fun x => 2*√(4*scale t Q)*x) (Real.sq_sqrt hw.le)]

theorem mass_upper (h : small t) (hq : Large t Q) (hu : Q ≤ S) :
    mass (data t S) Q ≤ 16*scale t Q/t := by
  have hl := floor_pos t (hq.pos h)
  have he := scale_pos t (hq.pos h)
  have hm := (floor_span h hq).trans hu
  have hi := density_integrable (data t S) (pot t S Q) (w := fun _ => 1)
    continuousOn_const hl ((hq.mono hu).pos h)
  rw [mass_trim h hq hu]
  refine (majorant_neg hl hm (show -t/2 < 0 by linarith [h.1])
    (by positivity : 0 ≤ 2*√(4*scale t Q)) hi
    (fun r hr => density_upper h hq hu (hl.trans_le hr.1) hr.2)).trans_eq ?_
  have hh : (floorQ t Q)^(-t/2) = √(4*scale t Q) := by
    rw [← half_power hl (-t)]
    exact congrArg Real.sqrt (floor_power h (hq.pos h))
  rw [hh]
  have hd := h.1
  field_simp
  nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 4*scale t Q)]

lemma first_upper (h : small t) (hq : Large t Q) (hu : Q ≤ S) :
    first (data t S) Q ≤ Q * mass (data t S) Q := by
  have hs := hq.mono hu
  refine moment_upper (floor_pos t (hs.pos h)) (floor_span h hs) continuousOn_id ?_
  intro r hr hv
  by_contra! hn
  exact ((width_pos ((hq.pos h).trans hn)).mpr hv).ne'
    (width_off_high h hq hu hn.le hr.2)

lemma inverse_upper (h : small t) (hq : Large t Q) (hu : Q ≤ S) :
    inverse (data t S) Q ≤ (1/floorQ t Q) * mass (data t S) Q := by
  have hs := hq.mono hu
  refine moment_upper (floor_pos t (hs.pos h)) (floor_span h hs) inv_cont ?_
  intro r hr hv
  have hp := (floor_pos t (hs.pos h)).trans_le hr.1
  apply one_div_le_one_div_of_le (floor_pos t (hq.pos h))
  by_contra! hn
  exact ((width_pos hp).mpr hv).ne' (width_off_low h hq hu hp hn.le)

end CrossZero.Power.Positive
