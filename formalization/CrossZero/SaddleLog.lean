module

public import CrossZero.SaddleWeight

@[expose] public section

/-! A logarithmic lower bound for the change of the Abelian integral
at a finite upper saddle. -/
noncomputable section
open Set Filter Topology Real MeasureTheory
namespace CrossZero.Melnikov

variable {S R Q m L : ℝ} {w : ℝ → ℝ}

lemma diff_integrable (hw : ContinuousOn w (Ioi 0)) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun r => w r * diff S Q r) volume a b := by
  refine ContinuousOn.intervalIntegrable ?_
  intro r hr
  have hp : 0 < r := (lt_min ha hb).trans_le hr.1
  exact ((hw.continuousAt (Ioi_mem_nhds hp)).mul (diff_cont S Q hp)).continuousWithinAt

lemma log_integral (hr : R < Q) (hu : Q < S) :
    (∫ r in R..Q, 1/(S-r)) = log (S-R) - log (S-Q) := by
  have h (r) (hr' : r ∈ uIcc R Q) : 0 < S-r := by
    rw [uIcc_of_le hr.le] at hr'
    exact sub_pos.mpr (hr'.2.trans_lt hu)
  have hi : ContinuousOn (fun r => 1/(S-r)) (uIcc R Q) :=
    continuousOn_const.div (continuousOn_const.sub continuousOn_id) (fun r hr' => (h r hr').ne')
  have hd (r) (hr' : r ∈ uIcc R Q) : HasDerivAt (fun r => -log (S-r)) (1/(S-r)) r := by
    refine (((hasDerivAt_id' r).const_sub S).log (h _ hr').ne').neg.congr_deriv ?_
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi.intervalIntegrable]
  ring

lemma tail_estimate (hR : 2 ≤ R) (hr : R < Q) (hu : Q < S) (hm : 0 < m)
    (hw : ContinuousOn w (Ioi 0)) (he : ∀ r ∈ Icc R S, m ≤ w r) :
    (m*gap S Q)*(log (S-R)-log (S-Q)) ≤ ∫ r in R..S, w r * diff S Q r := by
  have hp : 0 < R := by linarith
  have hq := hp.trans hr
  have hs := hq.trans hu
  have hh := hR.trans hr.le
  have ht := gap_pos hh hu
  have hi : ContinuousOn (fun r => 1/(S-r)) (uIcc R Q) := by
    rw [uIcc_of_le hr.le]
    exact continuousOn_const.div (continuousOn_const.sub continuousOn_id)
      (fun _ h => (sub_pos.mpr (h.2.trans_lt hu)).ne')
  have hn : 0 ≤ᵐ[volume.restrict (Ioc R S)] fun r => w r * diff S Q r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r h
    exact mul_nonneg (hm.le.trans (he r (Ioc_subset_Icc_self h))) (diff_nonneg hh hu _)
  rw [← log_integral hr hu,← intervalIntegral.integral_const_mul]
  refine le_trans ?_ (intervalIntegral.integral_mono_interval le_rfl hr.le hu.le hn
    (diff_integrable hw hp hs))
  refine intervalIntegral.integral_mono_on hr.le (hi.intervalIntegrable.const_mul _)
    (diff_integrable hw hp hq) ?_
  intro r h
  rw [mul_assoc,← mul_div_assoc,mul_one]
  have hl := diff_large (hR.trans h.1) h.2 hu
  exact (mul_le_mul_of_nonneg_left hl hm.le).trans (mul_le_mul_of_nonneg_right
    (he r ⟨h.1,h.2.trans hu.le⟩) (diff_nonneg hh hu r))

lemma log_cut (hR : R < S) (C : ℝ) :
    ∃ Q ∈ Ioo R S, C < log (S-R)-log (S-Q) := by
  let t := log (S-R) - (|C|+1)
  have h : exp t < S-R := by
    have he := exp_lt_exp.mpr (show t < log (S-R) by unfold t; linarith [abs_nonneg C])
    rwa [exp_log (sub_pos.mpr hR)] at he
  refine ⟨S-exp t,⟨by linarith,by linarith [exp_pos t]⟩,?_⟩
  rw [sub_sub_cancel,log_exp]
  unfold t
  linarith [le_abs_self C]

lemma positive_tail (hw : ContinuousOn w (Ioi 0)) (hs : 0 < S)
    (he : 0 < w S) (hL : L < S) :
    ∃ R ∈ Ioo L S, ∃ m > 0, ∀ r ∈ Icc R S, m ≤ w r := by
  have hh := (hw.continuousAt (Ioi_mem_nhds hs)).eventually (lt_mem_nhds (half_lt_self he))
  obtain ⟨ε,hε,h⟩ := (nhds_basis_Icc_pos S).eventually_iff.mp hh
  obtain ⟨R,hR,hR'⟩ := exists_between (max_lt hL (sub_lt_self S hε))
  exact ⟨R,⟨(le_max_left _ _).trans_lt hR,hR'⟩,_,half_pos he,fun r hr =>
    le_of_lt (h (show r ∈ Icc (S-ε) (S+ε) from
      ⟨((le_max_right _ _).trans hR.le).trans hr.1,by linarith [hr.2]⟩))⟩

end CrossZero.Melnikov
