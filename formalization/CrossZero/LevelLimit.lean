module

public import CrossZero.PowerOval

@[expose] public section

/-! A compact level-set criterion for two-sided spherical convergence.
Accessibility of a zero through negative values is required even at the
singular points of the limiting curve. -/
noncomputable section
open Set Filter Topology Metric
namespace CrossZero
namespace Levels

def cut (K : Orbit) (f : Plane → ℝ) (e : ℝ) : Orbit := K ∩ f ⁻¹' {e}

variable {K : Orbit} {f : Plane → ℝ} {ε : ℝ}

lemma upper (hk : IsCompact K) (hf : Continuous f) (hε : 0 < ε) :
    ∀ᶠ e in 𝓝 (0:ℝ), ∀ z ∈ K, f z = e → ∃ x ∈ cut K f 0,
      dist (poincareEmbed z) (poincareEmbed x) < ε := by
  apply hk.eventually_forall_of_forall_eventually
  intro z hz
  by_cases he : f z = 0
  · have ht : Tendsto (fun v : ℝ × Plane => poincareEmbed v.2) (𝓝 (0,z)) (𝓝 (poincareEmbed z)) :=
      (continuous_poincareEmbed.comp continuous_snd).tendsto _
    filter_upwards [ht.eventually (ball_mem_nhds _ hε)] with v hv _
    exact ⟨z,⟨hz,he⟩,hv⟩
  have hc : ContinuousAt (fun v : ℝ × Plane => f v.2 - v.1) (0,z) := by fun_prop
  filter_upwards [hc.eventually_ne (show f z - 0 ≠ 0 by simpa)] with v hv h
  exact (hv (sub_eq_zero.mpr h)).elim

lemma lower (hk : IsCompact K) (hc : Convex ℝ K) (hf : Continuous f)
    (hd : cut K f 0 ⊆ closure (K ∩ f ⁻¹' Iio 0)) (hε : 0 < ε) :
    ∀ᶠ e in 𝓝 (0:ℝ), ∀ z ∈ cut K f 0, e ≤ 0 → ∃ x ∈ cut K f e,
      dist (poincareEmbed z) (poincareEmbed x) < ε := by
  have hzero : IsCompact (cut K f 0) := hk.inter_right (isClosed_singleton.preimage hf)
  apply hzero.eventually_forall_of_forall_eventually
  intro z hz
  obtain ⟨δ,hδ,he⟩ := Metric.continuousAt_iff.mp (continuous_poincareEmbed.continuousAt (x := z))
    (ε/2) (half_pos hε)
  obtain ⟨w,⟨hw,hfw⟩,hw'⟩ := Metric.mem_closure_iff.mp (hd hz) δ hδ
  change f w < 0 at hfw
  have hu : IsPreconnected (K ∩ ball z δ) := (hc.inter (convex_ball z δ)).isPreconnected
  have ht : Tendsto (fun v : ℝ × Plane => poincareEmbed v.2) (𝓝 (0,z)) (𝓝 (poincareEmbed z)) :=
    (continuous_poincareEmbed.comp continuous_snd).tendsto _
  filter_upwards [(continuous_fst.tendsto ((0:ℝ),z)).eventually (lt_mem_nhds hfw),
    ht.eventually (ball_mem_nhds _ (half_pos hε))] with v hv hv' hn
  have hz' : f z = 0 := hz.2
  obtain ⟨x,⟨hx,hx'⟩,hfx⟩ := hu.intermediate_value
    ⟨hw,mem_ball.mpr ((dist_comm _ _).trans_lt hw')⟩ ⟨hz.1,mem_ball_self hδ⟩ hf.continuousOn
    (show v.1 ∈ Icc (f w) (f z) from ⟨le_of_lt hv,hn.trans_eq hz'.symm⟩)
  exact ⟨x,⟨hx,hfx⟩,(dist_triangle _ (poincareEmbed z) _).trans_lt
    ((add_lt_add (mem_ball.mp hv') ((dist_comm _ _).trans_lt (he hx'))).trans_eq (add_halves ε))⟩

theorem converge (hk : IsCompact K) (hc : Convex ℝ K) (hf : Continuous f)
    (hd : cut K f 0 ⊆ closure (K ∩ f ⁻¹' Iio 0)) (hε : 0 < ε) :
    ∀ᶠ e in 𝓝 (0:ℝ), e ≤ 0 →
      cycleHausdorffDist (cut K f e) (poincareEmbed '' cut K f 0) < ε := by
  filter_upwards [upper hk hf (half_pos hε),lower hk hc hf hd (half_pos hε)] with e he hl hn
  refine lt_of_le_of_lt (hausdorffDist_le_of_mem_dist (half_pos hε).le ?_ ?_) (half_lt_self hε)
  · rintro _ ⟨z,hz,rfl⟩
    obtain ⟨x,hx,h⟩ := he z hz.1 hz.2
    exact ⟨_,mem_image_of_mem _ hx,h.le⟩
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨x,hx,h⟩ := hl z hz hn
  exact ⟨_,mem_image_of_mem _ hx,h.le⟩

end Levels
end CrossZero
