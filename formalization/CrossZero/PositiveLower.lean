module

public import CrossZero.PositiveWeight

@[expose] public section

/-! On a compact subinterval away from the upper saddle, the total
negative contribution is at most a constant times the energy gap. -/
noncomputable section
open Set Filter Topology Real
namespace CrossZero.Power.Positive

variable {t S K D R : ℝ}

lemma repair_lower (h : small t) (hs : Large t S) (hK : 0 ≤ K) (hD : 0 ≤ D) :
    ∃ C, ∀ r ∈ Icc (floorQ t S) (1/2), 0 ≤ coef t S K D C r := by
  let b := K+D/floorQ t S
  have hp := floor_pos t (hs.pos h)
  have hb : 0 ≤ b := by unfold b; positivity
  refine ⟨2*b,?_⟩
  intro r hr
  have hr' := hp.trans_le hr.1
  have h₁ := div_le_div_of_nonneg_left hD hp hr.1
  have h₂ : 1/2 ≤ force S r := by
    unfold force Melnikov.force
    linarith [hr.2,mul_nonneg (Melnikov.c_pos (hs.one h)).le (sq_nonneg r)]
  have hz := Z_ge h hr' (show r ≤ 1 by linarith [hr.2])
  have hw := Z_pos t hr'
  have hz' : √(Z t r) ≤ Z t r := Real.sqrt_le_iff.mpr ⟨hw.le,by nlinarith⟩
  have hn : -b ≤ weight K D r := by unfold weight b; linarith
  have he := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 2*b*Z t r by positivity)
  apply div_nonneg _ hr'.le
  linarith [mul_le_mul_of_nonneg_left hn (sqrt_nonneg (Z t r)),mul_le_mul_of_nonneg_right hz' hb]

lemma upper_positive (h : small t) (hs : Large t S) (hk : K+1 < S) (hd : D ≤ 1)
    (C : ℝ) : 0 < coef t S K D C S := by
  have hp := hs.pos h
  have hz := Z_pos t hp
  have hd' : D/S ≤ 1 := (div_le_one hp).mpr (hd.trans (hs.one h).le)
  rw [coef,force,Melnikov.force_saddle hp,mul_zero,add_zero,weight]
  exact div_pos (mul_pos (sqrt_pos.mpr hz) (by linarith)) hp

lemma lower_estimate {w : ℝ → ℝ} (ht : small t) (hS : Large t S) (hR : R < S)
    (hw : ContinuousOn w (Ioi 0)) (hl : ∀ r ∈ Icc (floorQ t S) (1/2), 0 ≤ w r) :
    ∃ M ≥ 0, ∀ Q, 2 ≤ Q → Q < S → ∀ r ∈ Icc (floorQ t S) R,
      -(M*gap t S Q) ≤ w r * diff t S Q r := by
  have hc : ContinuousOn (fun r => w r*2 / sheet t S (pot t S S) r) (Icc (1/2) R) := by
    intro r hr
    have hp : 0 < r := by linarith [hr.1]
    exact (((hw.continuousAt (Ioi_mem_nhds hp)).mul continuousAt_const).div
      (sheet_continuous hp t S (pot t S S))
      (saddle_sheet_pos ht hS hr.1 (hr.2.trans_lt hR)).ne').continuousWithinAt
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  let M := max 0 C
  have hm : 0 ≤ M := le_max_left _ _
  refine ⟨M,hm,?_⟩
  intro Q hQ hu r hr
  have hg := gap_pos ht hS hQ hu
  have hn : -(M*gap t S Q) ≤ 0 := neg_nonpos.mpr (mul_nonneg hm hg.le)
  have hd := diff_nonneg ht hS hQ hu r
  rcases le_total r (1/2) with h|h
  · exact hn.trans (mul_nonneg (hl r ⟨hr.1,h⟩) hd)
  rcases le_total 0 (w r) with hp|hp
  · exact hn.trans (mul_nonneg hp hd)
  have h₁ := hC r ⟨h,hr.2⟩
  rw [Real.norm_eq_abs,abs_le] at h₁
  have h₂ : -M ≤ w r * 2 / sheet t S (pot t S S) r :=
    (neg_le_neg (le_max_right _ _)).trans h₁.1
  have hv := sheet_diff_upper (sub_pos.mp hg).le (saddle_sheet_pos ht hS h (hr.2.trans_lt hR))
  calc
    _ = -M * gap t S Q := by ring
    _ ≤ w r * 2 / sheet t S (pot t S S) r * gap t S Q := mul_le_mul_of_nonneg_right h₂ hg.le
    _ = w r * (2*(pot t S S-pot t S Q)/sheet t S (pot t S S) r) := by unfold gap; ring
    _ ≤ _ := mul_le_mul_of_nonpos_left hv hp

end CrossZero.Power.Positive
