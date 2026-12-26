module

public import CrossZero.PositiveLower

@[expose] public section

/-! A logarithmic lower bound for the change of the Abelian integral
at a finite upper saddle. -/
noncomputable section
open Set Filter Topology Real MeasureTheory
namespace CrossZero.Power.Positive

variable {t S R Q m L : ℝ} {w : ℝ → ℝ}

lemma diff_integrable (hw : ContinuousOn w (Ioi 0)) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun r => w r * diff t S Q r) volume a b := by
  refine ContinuousOn.intervalIntegrable ?_
  intro r hr
  have hp : 0 < r := (lt_min ha hb).trans_le hr.1
  exact ((hw.continuousAt (Ioi_mem_nhds hp)).mul (diff_cont t S Q hp)).continuousWithinAt

lemma tail_estimate (ht₀ : small t) (hs₀ : Large t S) (hR : 2 ≤ R) (hr : R < Q) (hu : Q < S) (hm : 0 < m)
    (hw : ContinuousOn w (Ioi 0)) (he : ∀ r ∈ Icc R S, m ≤ w r) :
    (m*gap t S Q)*(log (S-R)-log (S-Q)) ≤ ∫ r in R..S, w r * diff t S Q r := by
  have hp : 0 < R := by linarith
  have hq := hp.trans hr
  have hs := hq.trans hu
  have hh := hR.trans hr.le
  have ht := gap_pos ht₀ hs₀ hh hu
  have hi : ContinuousOn (fun r => 1/(S-r)) (uIcc R Q) := by
    rw [uIcc_of_le hr.le]
    exact continuousOn_const.div (continuousOn_const.sub continuousOn_id)
      (fun _ h => (sub_pos.mpr (h.2.trans_lt hu)).ne')
  have hn : 0 ≤ᵐ[volume.restrict (Ioc R S)] fun r => w r * diff t S Q r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r h
    exact mul_nonneg (hm.le.trans (he r (Ioc_subset_Icc_self h))) (diff_nonneg ht₀ hs₀ hh hu _)
  rw [← Melnikov.log_integral hr hu,← intervalIntegral.integral_const_mul]
  refine le_trans ?_ (intervalIntegral.integral_mono_interval le_rfl hr.le hu.le hn
    (diff_integrable hw hp hs))
  refine intervalIntegral.integral_mono_on hr.le (hi.intervalIntegrable.const_mul _)
    (diff_integrable hw hp hq) ?_
  intro r h
  rw [mul_assoc,← mul_div_assoc,mul_one]
  have hl := diff_large ht₀ hs₀ (hR.trans h.1) h.2 hu
  exact (mul_le_mul_of_nonneg_left hl hm.le).trans (mul_le_mul_of_nonneg_right
    (he r ⟨h.1,h.2.trans hu.le⟩) (diff_nonneg ht₀ hs₀ hh hu r))

theorem saddle_dominates (ht : small t) (hL : Large t L) (hS : L < S) (hw : ContinuousOn w (Ioi 0))
    (hl : ∀ r ∈ Icc (floorQ t S) (1/2), 0 ≤ w r) (he : 0 < w S) :
    ∃ Q ∈ Ioo L S, 0 < ∫ r in floorQ t S..S, w r * diff t S Q r := by
  have hbig := hL.high ht
  have hs₀ := hL.mono hS.le
  have hs := hs₀.pos ht
  obtain ⟨R,⟨h₁,h₂⟩,m,hm,ha⟩ := Melnikov.positive_tail hw hs he hS
  obtain ⟨M,_,hb⟩ := lower_estimate ht hs₀ h₂ hw hl
  obtain ⟨Q,⟨hR,hQ⟩,hc⟩ := Melnikov.log_cut h₂ ((R-floorQ t S)*M/m)
  refine ⟨Q,⟨h₁.trans hR,hQ⟩,?_⟩
  have hr : 0 < R := by linarith
  have hr' : 2 ≤ R := by linarith
  have hq := hr'.trans hR.le
  have hf : floorQ t S ≤ R := by linarith [floor_lt ht hs₀]
  have hi := diff_integrable (Q := Q) (t := t) (S := S) hw (floor_pos t hs) hr
  have hb' := intervalIntegral.integral_mono_on hf intervalIntegrable_const hi (hb Q hq hQ)
  rw [intervalIntegral.integral_const,smul_eq_mul] at hb'
  have ha' := tail_estimate ht hs₀ hr' hR hQ hm hw ha
  rw [← intervalIntegral.integral_add_adjacent_intervals hi (diff_integrable hw hr hs)]
  have hd := mul_lt_mul_of_pos_right ((div_lt_iff₀ hm).mp hc) (gap_pos ht hs₀ hq hQ)
  linarith only [hd,ha',hb']

theorem J_drop {K D : ℝ} (ht : small t) (hL : Large t L) (hS : L < S)
    (hK : 0 ≤ K) (hk : K+1 < S) (hd : 0 ≤ D) (hd' : D ≤ 1) :
    ∃ Q ∈ Ioo L S, J (data t S) K D Q < J (data t S) K D S := by
  have hs := hL.mono hS.le
  obtain ⟨C,hC⟩ := repair_lower ht hs hK hd
  obtain ⟨Q,hQ,h⟩ := saddle_dominates ht hL hS (coef_cont t S K D C)
    hC (upper_positive ht hs hk hd' C)
  rw [← J_difference ht (hL.mono hQ.1.le) hQ.2 K D C] at h
  exact ⟨Q,hQ,sub_pos.mp h⟩

theorem three_signs {K : ℝ} (ht : small t) (hL : Large t L) (hK : 0 ≤ K)
    (hk : K+1 < L) (hb : 8192*(K+1)/t < √L) :
    ∀ᶠ S in atTop, ∃ Q ∈ Ioo L S, ∃ D > 0, D < floorQ t L ∧
      J (data t S) K D Q < 0 ∧ 0 < J (data t S) K D S := by
  filter_upwards [balance ht hL hK hb] with S h
  obtain ⟨hs,hp,hd,he⟩ := h
  have hh := hL.mono hs.le
  have hu := hh.pos ht
  have hl := floor_pos t hu
  have hm := hd.trans (floor_lt ht hL)
  obtain ⟨Q,hQ,h⟩ := J_drop ht hL hs hK (hk.trans hs) hp.le
    (show matchD t S K ≤ 1 by linarith)
  rw [he] at h
  have hc : Continuous (fun D => J (data t S) K D Q) := by
    simp_rw [J_eq (S := data t S) hl hu]
    fun_prop
  obtain ⟨D,hD,hn⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT hp)).and
    ((hc.continuousAt.eventually (gt_mem_nhds h)).filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨Q,hQ,D,hD.1,hD.2.trans hd,hn,?_⟩
  rw [J_eq (S := data t S) hl hu] at he ⊢
  linarith [mul_lt_mul_of_pos_right hD.2 (inverse_pos ht hh)]

end CrossZero.Power.Positive
