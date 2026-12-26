module

public import CrossZero.TriangleLevels

@[expose] public section

/-! Hausdorff convergence to all three sides at a fixed finite U.
The critical equation is zero on the bottom. Moving any boundary
point slightly towards the origin makes it strictly negative. -/
noncomputable section
open Set Filter Topology Real MeasureTheory
namespace CrossZero.Power.Upper.Triangle

open Metric

variable {U ε : ℝ} {z : Plane}

lemma upper (hu : 2 < U) (hε : 0 < ε) :
    ∀ᶠ x in 𝓝 (exponent U,U), ∀ z ∈ box U, residue U x z = 0 →
      ∃ w ∈ outline U, dist (poincareEmbed z) (poincareEmbed w) < ε := by
  apply (compact_box U).eventually_forall_of_forall_eventually
  intro z hz
  by_cases he : residue U (exponent U,U) z = 0
  · have hh := (continuous_poincareEmbed.comp continuous_snd).tendsto ((exponent U,U),z)
    filter_upwards [hh.eventually (ball_mem_nhds _ hε)] with v hv _
    exact ⟨z,critical_zero hu hz he,hv⟩
  have hc := joint_cont (x := (exponent U,U)) (exponent_pos hu) U z
  filter_upwards [hc.eventually_ne he] with v hv hv'
  exact (hv hv').elim

lemma inner_near (hu : 2 < U) (hz : z ∈ outline U) {δ : ℝ} (hd : 0 < δ) :
    ∃ w ∈ box U ∩ ball z δ, residue U (exponent U,U) w < 0 := by
  have ht : Tendsto (fun t : ℝ => t • z) (𝓝[<] 1) (𝓝 z) := by
    simpa using ((show Continuous (fun t : ℝ => t • z) by fun_prop).tendsto 1).mono_left
      (nhdsWithin_le_nhds (s := Iio 1))
  obtain ⟨t,ht',hh⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT (zero_lt_one : (0:ℝ)<1))).and
    (ht.eventually (ball_mem_nhds _ hd))).exists
  obtain ⟨ha,hb,hc⟩ := approach hu hz ht'
  exact ⟨t • z,⟨ha,hh⟩,critical_negative hu hb hc⟩

lemma lower (hu : 2 < U) (hε : 0 < ε) :
    ∀ᶠ x in 𝓝 (exponent U,U), ∀ z ∈ outline U, z ∈ box U → 0 ≤ residue U x z →
      ∃ w ∈ box U, residue U x w = 0 ∧ dist (poincareEmbed z) (poincareEmbed w) < ε := by
  apply (compact_outline U).eventually_forall_of_forall_eventually
  intro z hz
  obtain ⟨δ,hδ,he⟩ := Metric.continuousAt_iff.mp (continuous_poincareEmbed.continuousAt (x := z))
    (ε/2) (half_pos hε)
  obtain ⟨w,hw,hfw⟩ := inner_near hu hz hδ
  have hcc := ((convex_box U).inter (convex_ball z δ)).isPreconnected
  have ht := (continuous_poincareEmbed.comp continuous_snd).tendsto ((exponent U,U),z)
  have hc := (horizontal_cont (x := (exponent U,U)) (exponent_pos hu) U w).tendsto.comp
    (continuous_fst.continuousAt (x := ((exponent U,U),z)))
  have hd : ContinuousAt (fun y : (ℝ × ℝ) × Plane => y.1.1) ((exponent U,U),z) := by fun_prop
  filter_upwards [hc.eventually (gt_mem_nhds hfw),ht.eventually (ball_mem_nhds _ (half_pos hε)),
    (continuous_snd.tendsto ((exponent U,U),z)).eventually (ball_mem_nhds _ hδ),
    hd.eventually (lt_mem_nhds (exponent_pos hu))] with v hv hv' hb hp hbox hn
  obtain ⟨y,⟨hy,hy'⟩,heq⟩ := hcc.intermediate_value hw ⟨hbox,hb⟩
    (vertical_cont (x := v.1) hp U).continuousOn
    (show (0:ℝ) ∈ Icc (residue U v.1 w) (residue U v.1 v.2) from ⟨le_of_lt hv,hn⟩)
  exact ⟨y,hy,heq,(dist_triangle _ (poincareEmbed z) _).trans_lt
    ((add_lt_add (mem_ball.mp hv') ((dist_comm _ _).trans_lt (he hy'))).trans_eq (add_halves ε))⟩

theorem convergence (hu : 2 < U) (hε : 0 < ε) :
    ∀ᶠ x in 𝓝 (exponent U,U), ∀ (S : Data) M, S.U = U → S.d = x.1 →
      Window S M → M ≤ x.2 → x.2 < U →
      cycleHausdorffDist ((ref S).rootOrbit x.2) (picture U) < ε := by
  filter_upwards [upper hu (half_pos hε),lower hu (half_pos hε)] with x ha hb S M hU hd h hl hr
  subst U
  rcases x with ⟨d,Q⟩
  change S.d = d at hd
  subst d
  refine lt_of_le_of_lt (hausdorffDist_le_of_mem_dist (half_pos hε).le ?_ ?_) (half_lt_self hε)
  · rintro _ ⟨z,hz,rfl⟩
    obtain ⟨hp,he⟩ := (oval_iff h hl hr).mp hz
    obtain ⟨w,hw,h'⟩ := ha z hp he
    exact ⟨_,mem_image_of_mem _ hw,h'.le⟩
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨w,hw,he,h'⟩ := hb z hz hz.1 (boundary_pos h hl hr hz).le
  exact ⟨_,mem_image_of_mem _ ((oval_iff h hl hr).mpr ⟨hw,he⟩),h'.le⟩

end CrossZero.Power.Upper.Triangle
