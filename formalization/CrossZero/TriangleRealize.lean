module

public import CrossZero.TriangleConvergence

@[expose] public section

/-! Simultaneous realization at a fixed triangular centre. The
coefficient neighbourhood and the spherical tolerance are arbitrary. -/
noncomputable section
open Set Filter Topology Real MeasureTheory
namespace CrossZero.Power.Upper.Triangle

lemma ref_model (S : Data) {M : ℝ} (h : Window S M) :
    ref S = ref (model S.U S.d) := by rw [ref,h.saddle.2.2.1]; rfl

theorem three :
    ∀ᶠ U : ℝ in atTop, ∀ ε > (0:ℝ), ∀ P : Params → Prop, (∀ᶠ p in 𝓝 (centre U), P p) →
      ∃ p : Params, P p ∧ Realizes p.field (picture U) 3 ε := by
  filter_upwards [windows,eventually_gt_atTop 1024] with U hw hu ε hε P hp
  obtain ⟨s,hs,t,ht,he⟩ := mem_nhds_prod_iff.mp
    (convergence (by linarith : 2 < U) hε)
  obtain ⟨a,b,hab,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp ht
  obtain ⟨M,hm,hm'⟩ := exists_between (max_lt hu hab.1)
  have hc : Continuous (fun d : ℝ => ref (model U d)) := by unfold ref model; fun_prop
  have hh := ((hc.tendsto (exponent U)).eventually (eventually_eventually_nhds.mpr hp))
  obtain ⟨d,⟨hd,hP⟩,S,hU,hd',hw',hs'⟩ := (((eventually_mem_set.mpr hs).and hh).filter_mono
    nhdsWithin_le_nhds |>.and (hw M ((le_max_left _ _).trans hm.le) hm')).exists
  have hP' : ∀ᶠ p in 𝓝 (ref S), P p := by rw [ref_model S hw',hU,hd']; exact hP
  refine realize hw' hs' ?_ hP'
  intro Q hQ
  rw [hU] at hQ
  have hmem : (d,Q) ∈ s ×ˢ t := ⟨hd,hsub ⟨((le_max_right _ _).trans_lt hm).trans_le hQ.1,
    hQ.2.trans hab.2⟩⟩
  exact he hmem S M hU hd' hw' hQ.1 hQ.2

end CrossZero.Power.Upper.Triangle
