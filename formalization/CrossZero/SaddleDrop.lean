module

public import CrossZero.SaddleLog

@[expose] public section

/-! A matched outer integral has a strictly smaller value at a
regular height arbitrarily close to the upper saddle. -/
noncomputable section
open Set Filter Topology Real MeasureTheory
namespace CrossZero.Melnikov

variable {S L K D : ℝ} {w : ℝ → ℝ}

theorem saddle_dominates (hL : 64 ≤ L) (hS : L < S) (hw : ContinuousOn w (Ioi 0))
    (hl : ∀ r ∈ Icc (floorQ S) (1/2), 0 ≤ w r) (he : 0 < w S) :
    ∃ Q ∈ Ioo L S, 0 < ∫ r in floorQ S..S, w r * diff S Q r := by
  have hs : 0 < S := by linarith
  obtain ⟨R,⟨h₁,h₂⟩,m,hm,ha⟩ := positive_tail hw hs he hS
  obtain ⟨M,_,hb⟩ := lower_estimate (hL.trans hS.le) h₂ hw hl
  obtain ⟨Q,⟨hR,hQ⟩,hc⟩ := log_cut h₂ ((R-floorQ S)*M/m)
  refine ⟨Q,⟨h₁.trans hR,hQ⟩,?_⟩
  have hr : 0 < R := by linarith
  have hr' : 2 ≤ R := by linarith
  have hq := hr'.trans hR.le
  have hf : floorQ S ≤ R := by linarith [floor_lt (show 1 < S by linarith)]
  have hi := diff_integrable (Q := Q) (S := S) hw (floor_pos S) hr
  have hb' := intervalIntegral.integral_mono_on hf intervalIntegrable_const hi (hb Q hq hQ)
  rw [intervalIntegral.integral_const,smul_eq_mul] at hb'
  have ha' := tail_estimate hr' hR hQ hm hw ha
  rw [← intervalIntegral.integral_add_adjacent_intervals hi (diff_integrable hw hr hs)]
  have hd := mul_lt_mul_of_pos_right ((div_lt_iff₀ hm).mp hc) (gap_pos hq hQ)
  linarith only [hd,ha',hb']

theorem J_drop (hL : 64 ≤ L) (hS : L < S) (hK : 0 ≤ K)
    (hK' : 2048*(K+1) < S) (hd : 0 ≤ D) (hd' : D ≤ 1) :
    ∃ Q ∈ Ioo L S, J S K D Q < J S K D S := by
  have hs := hL.trans hS.le
  obtain ⟨C,hC⟩ := repair_lower hs hK hd
  obtain ⟨Q,hQ,h⟩ := saddle_dominates hL hS (coef_cont S K D C)
    hC (upper_positive hs hK' hd' C)
  rw [← J_difference (hL.trans hQ.1.le) hQ.2 K D C] at h
  exact ⟨Q,hQ,sub_pos.mp h⟩

theorem three_signs (hL : 64 ≤ L) (hS : L < S) (hK : 0 ≤ K)
    (hK' : 2048*(K+1) < L) (hd : matchD S K < floorQ L) :
    ∃ Q ∈ Ioo L S, ∃ D > 0, D < floorQ L ∧ J S K D Q < 0 ∧ 0 < J S K D S := by
  have hs := hL.trans hS.le
  have hp := match_pos hs hK (show 2048*K < S by linarith)
  have hm := hd.trans (floor_lt (show 1 < L by linarith))
  obtain ⟨Q,hQ,h⟩ := J_drop hL hS hK (hK'.trans hS) hp.le (show matchD S K ≤ 1 by linarith)
  rw [match_exact hs] at h
  have hc : Continuous (fun D => J S K D Q) := by
    simp_rw [J_eq (show 0 < S by linarith)]
    fun_prop
  obtain ⟨D,hD,he⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT hp)).and
    ((hc.continuousAt.eventually (gt_mem_nhds h)).filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨Q,hQ,D,hD.1,hD.2.trans hd,he,?_⟩
  have he' := match_exact hs K
  rw [J_eq (show 0 < S by linarith)] at he' ⊢
  linarith [mul_lt_mul_of_pos_right hD.2 (inv_saddle_pos hs)]

end CrossZero.Melnikov
