module

public import CrossZero.PositiveData

@[expose] public section

/-! All sufficiently high turns below the chosen saddle belong to
the regular band, with bounds also at the saddle energy. -/
noncomputable section
open Set Filter Topology Real
namespace CrossZero.Power.Positive

variable {t S Q r : ℝ}

lemma inv_large (h : small t) : 32 ≤ 1/t := (le_div_iff₀ h.1).mpr (by linarith [h.2])

lemma pot_lower (h : small t) (hs : 1 < S) (hr : 0 < r) (hu : r ≤ S) :
    scale t r/3 ≤ pot t S r := by
  have hw := Z_pos t hr
  rw [pot_eq h,scale,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith [shape_lower h hs hr hu,inv_large h]) hw.le

lemma pot_pos (h : small t) (hs : 1 < S) (hr : 0 < r) (hu : r ≤ S) : 0 < pot t S r :=
  (div_pos (scale_pos t hr) (by norm_num : (0:ℝ)<3)).trans_le (pot_lower h hs hr hu)

lemma pot_upper (h : small t) (hs : 1 < S) (hr : 1/t ≤ r) : pot t S r ≤ 3*scale t r := by
  have hp : 0 < r := by linarith [inv_large h]
  rw [pot_eq h,scale,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by linarith [shape_upper h hs hp]) (Z_pos t hp).le

lemma Large.threshold (hq : Large t Q) (h : small t) : 1/t ≤ Q/128 := by
  have := hq.big h
  rw [show (128:ℝ)/t = 128*(1/t) by ring] at this
  linarith

lemma Large.energy_upper (hq : Large t Q) (h : small t) (hs : 1 < S) :
    pot t S Q ≤ 3 * Positive.scale t Q :=
  pot_upper h hs (by linarith [hq.threshold h,hq.pos h])

lemma pot_floor (h : small t) (hq : Large t Q) (hu : Q ≤ S) :
    pot t S Q < pot t S (floorQ t Q) := by
  have hp := hq.pos h
  have hs := (hq.one h).trans_le hu
  have hf := floor_pos t hp
  have hb := shape_lower h hs hf (by linarith [floor_lt h hq])
  have hh : 1 ≤ shape t S (floorQ t Q) := by linarith [inv_large h]
  rw [pot_eq h S (floorQ t Q),floor_power h hp]
  exact (hq.energy_upper h hs).trans_lt
    ((show 3*scale t Q < 4*scale t Q by linarith [scale_pos t hp]).trans_le
      (le_mul_of_one_le_right (by have := scale_pos t hp; positivity) hh))

lemma pot_middle (h : small t) (hq : Large t Q) (hu : Q ≤ S) (hr : r ∈ Icc (1/2:ℝ) 4) :
    pot t S r + 8*Z t r < pot t S Q := by
  have hs := (hq.one h).trans_le hu
  have hp : 0 < r := by linarith [hr.1]
  have hw : Z t r ≤ 2 := by
    refine (Z_anti h (show (0:ℝ)<1/2 by norm_num) hr.1).trans ?_
    have hc := Real.rpow_le_rpow_of_exponent_ge (show (0:ℝ) < 1/2 by norm_num)
      (show (1:ℝ)/2 ≤ 1 by norm_num) (show (-1:ℝ) ≤ -t by linarith [h.2])
    rw [Real.rpow_neg_one] at hc
    norm_num at hc
    exact hc
  have ha : pot t S r ≤ 2 * (1/t+8) := by
    rw [pot_eq h]
    exact mul_le_mul_of_nonneg_left (show shape t S r ≤ 1/t+8 by
      linarith [shape_upper h hs hp,hr.2]) (Z_pos t hp).le |>.trans
        (mul_le_mul_of_nonneg_right hw (by linarith [inv_large h]))
  have hb := hq.scale h
  rw [show (128:ℝ)/t = 128*(1/t) by ring] at hb
  linarith [inv_large h,pot_lower h hs (hq.pos h) hu]

lemma band (h : small t) (hq : Large t Q) (hu : Q < S) : Band (data t S) Q := by
  have hs := hq.mono hu.le
  have hv := V_strictMono (basic h hs) (show Q ∈ Icc (2:ℝ) S from
    ⟨by linarith [hq.high h],hu.le⟩) (show S ∈ Icc (2:ℝ) S from
      ⟨by linarith [hs.high h],le_rfl⟩) hu
  exact ⟨basic h hs,by linarith [hq.high h],hu,hv.trans (pot_floor h hs le_rfl),
    fun _ hr => pot_middle h hq hu.le hr⟩

lemma width_off_low (h : small t) (hq : Large t Q) (hu : Q ≤ S) (hr : 0 < r)
    (hl : r ≤ floorQ t Q) : width (data t S) (pot t S Q) r = 0 := by
  have hf := floor_lt h hq
  have he := (below_antitone (basic h (hq.mono hu))).antitoneOn
    ⟨hr,hl.trans hf.le⟩ ⟨floor_pos t (hq.pos h),hf.le⟩ hl
  exact width_zero hr ((pot_floor h hq hu).le.trans he)

lemma width_off_high (h : small t) (hq : Large t Q) (hu : Q ≤ S) (hr : Q ≤ r)
    (hl : r ≤ S) : width (data t S) (pot t S Q) r = 0 := by
  have he := (V_strictMono (basic h (hq.mono hu))).monotoneOn
    ⟨by change (2:ℝ) ≤ Q; linarith [hq.high h],hu⟩
    ⟨by change (2:ℝ) ≤ r; linarith [hq.high h],hl⟩ hr
  exact width_zero ((hq.pos h).trans_le hr) he

end CrossZero.Power.Positive
