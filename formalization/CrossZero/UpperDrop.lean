module

public import CrossZero.UpperSheet

@[expose] public section

/-! The endpoint logarithm for the signed difference of two levels. -/
noncomputable section
open Set Filter Topology Real MeasureTheory
namespace CrossZero.Power.Upper

variable {S : Data} {M R Q m L : ℝ} {w : ℝ → ℝ}

lemma lower_estimate (h₀ : Saddle S M) (hR : R < S.U)
    (hw : ContinuousOn w (Ioi 0)) (hl : ∀ r ∈ Icc S.l (1/2), 0 ≤ w r) :
    ∃ M ≥ 0, ∀ Q, 2 ≤ Q → Q < S.U → ∀ r ∈ Icc S.l R,
      -(M*gap S Q) ≤ w r * diff S Q r := by
  have hc : ContinuousOn (fun r => w r*2 / sheet S (V S S.U) r) (Icc (1/2) R) := by
    intro r hr
    have hp : 0 < r := by linarith [hr.1]
    exact (((hw.continuousAt (Ioi_mem_nhds hp)).mul continuousAt_const).div
      (sheet_continuous hp S (V S S.U))
      (saddle_sheet_pos h₀ hr.1 (hr.2.trans_lt hR)).ne').continuousWithinAt
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  let M := max 0 C
  have hm : 0 ≤ M := le_max_left _ _
  refine ⟨M,hm,?_⟩
  intro Q hQ hu r hr
  have hg := gap_pos h₀ hQ hu
  have hn : -(M*gap S Q) ≤ 0 := neg_nonpos.mpr (mul_nonneg hm hg.le)
  have hd := diff_nonneg h₀ hQ hu r
  rcases le_total r (1/2) with h|h
  · exact hn.trans (mul_nonneg (hl r ⟨hr.1,h⟩) hd)
  rcases le_total 0 (w r) with hp|hp
  · exact hn.trans (mul_nonneg hp hd)
  have h₁ := hC r ⟨h,hr.2⟩
  rw [Real.norm_eq_abs,abs_le] at h₁
  have h₂ : -M ≤ w r * 2 / sheet S (V S S.U) r :=
    (neg_le_neg (le_max_right _ _)).trans h₁.1
  have hv := sheet_diff_upper (sub_pos.mp hg).le (saddle_sheet_pos h₀ h (hr.2.trans_lt hR))
  calc
    _ = -M * gap S Q := by ring
    _ ≤ w r * 2 / sheet S (V S S.U) r * gap S Q := mul_le_mul_of_nonneg_right h₂ hg.le
    _ = w r * (2*(V S S.U-V S Q)/sheet S (V S S.U) r) := by unfold gap; ring
    _ ≤ _ := mul_le_mul_of_nonpos_left hv hp

lemma diff_integrable (hw : ContinuousOn w (Ioi 0)) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun r => w r * diff S Q r) volume a b := by
  refine ContinuousOn.intervalIntegrable ?_
  intro r hr
  have hp : 0 < r := (lt_min ha hb).trans_le hr.1
  exact ((hw.continuousAt (Ioi_mem_nhds hp)).mul (diff_cont S Q hp)).continuousWithinAt

lemma tail_estimate (h₀ : Saddle S M) (hR : 2 ≤ R) (hr : R < Q) (hu : Q < S.U) (hm : 0 < m)
    (hw : ContinuousOn w (Ioi 0)) (he : ∀ r ∈ Icc R S.U, m ≤ w r) :
    (m*gap S Q)*(log (S.U-R)-log (S.U-Q)) ≤ ∫ r in R..S.U, w r * diff S Q r := by
  have hp : 0 < R := by linarith
  have hq := hp.trans hr
  have hs := hq.trans hu
  have hh := hR.trans hr.le
  have ht := gap_pos h₀ hh hu
  have hi : ContinuousOn (fun r => 1/(S.U-r)) (uIcc R Q) := by
    rw [uIcc_of_le hr.le]
    exact continuousOn_const.div (continuousOn_const.sub continuousOn_id)
      (fun _ h => (sub_pos.mpr (h.2.trans_lt hu)).ne')
  have hn : 0 ≤ᵐ[volume.restrict (Ioc R S.U)] fun r => w r * diff S Q r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r h
    exact mul_nonneg (hm.le.trans (he r (Ioc_subset_Icc_self h))) (diff_nonneg h₀ hh hu _)
  rw [← Melnikov.log_integral hr hu,← intervalIntegral.integral_const_mul]
  refine le_trans ?_ (intervalIntegral.integral_mono_interval le_rfl hr.le hu.le hn
    (diff_integrable hw hp hs))
  refine intervalIntegral.integral_mono_on hr.le (hi.intervalIntegrable.const_mul _)
    (diff_integrable hw hp hq) ?_
  intro r h
  rw [mul_assoc,← mul_div_assoc,mul_one]
  have hl := diff_large h₀ (hR.trans h.1) h.2 hu
  exact (mul_le_mul_of_nonneg_left hl hm.le).trans (mul_le_mul_of_nonneg_right
    (he r ⟨h.1,h.2.trans hu.le⟩) (diff_nonneg h₀ hh hu r))

theorem saddle_dominates (h : Saddle S M) (hL : M ≤ L) (hS : L < S.U) (hw : ContinuousOn w (Ioi 0))
    (hl : ∀ r ∈ Icc S.l (1/2), 0 ≤ w r) (he : 0 < w S.U) :
    ∃ Q ∈ Ioo L S.U, 0 < ∫ r in S.l..S.U, w r * diff S Q r := by
  have hbig := h.low.trans_le hL
  have hs := h.pos
  obtain ⟨R,⟨h₁,h₂⟩,m,hm,ha⟩ := Melnikov.positive_tail hw hs he hS
  obtain ⟨M,_,hb⟩ := lower_estimate h h₂ hw hl
  obtain ⟨Q,⟨hR,hQ⟩,hc⟩ := Melnikov.log_cut h₂ ((R-S.l)*M/m)
  refine ⟨Q,⟨h₁.trans hR,hQ⟩,?_⟩
  have hr : 0 < R := by linarith
  have hr' : 2 ≤ R := by linarith
  have hq := hr'.trans hR.le
  have hf : S.l ≤ R := by linarith [h.basic.lt]
  have hi := diff_integrable (Q := Q) (S := S) hw h.basic.lp hr
  have hb' := intervalIntegral.integral_mono_on hf intervalIntegrable_const hi (hb Q hq hQ)
  rw [intervalIntegral.integral_const,smul_eq_mul] at hb'
  have ha' := tail_estimate h hr' hR hQ hm hw ha
  rw [← intervalIntegral.integral_add_adjacent_intervals hi (diff_integrable hw hr hs)]
  have hd := mul_lt_mul_of_pos_right ((div_lt_iff₀ hm).mp hc) (gap_pos h hq hQ)
  linarith only [hd,ha',hb']

end CrossZero.Power.Upper
