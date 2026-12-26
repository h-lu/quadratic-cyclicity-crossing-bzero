module

public import CrossZero.CornerPair

@[expose] public section

/-! Actual orbit gates and coverage of every escaping turn at the corner. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Corner
open Horizontal Fiber Saddle
variable {c s t u v a w κ y : ℝ} {p : Settings} {x : Family} {z : Plane}

variable {K : Set BasePoint} {N : ℕ} {b : Chart K (8+1)}
  {W : Weight b (N+1)} {M : ℝ}

namespace Pair
variable (h : Pair W c v)

lemma L_t : Tendsto h.L (𝓝 tip) (𝓝 0) := by
  simpa only [tip,h.L0] using h.L_c.continuousAt.tendsto
lemma R_t : Tendsto h.R (𝓝 tip) (𝓝 1) := by
  simpa only [h.R0] using h.R_c.continuousAt.tendsto
lemma flip : Tendsto (fun x : Family => x.1.flip) (𝓝 tip) (𝓝 rightP) := by
  simpa only [Function.comp_def,flip_origin,tip] using ((Settings.flip_c (n := 1)).continuous.comp
    (continuous_fst (Y := ℝ))).tendsto tip

lemma gates : ∀ᶠ x in 𝓝 tip, h.live x →
    Gates W c v x.1 (h.Q x) (h.L x) (h.R x) ∧ (x.1.actual c).regular (h.Q x) ∧
      ∃ k < 0, HasDerivAt (fun t => h.Q (x.1,t)) k x.2 := by
  have hl : Tendsto (fun x : Family => (x.1,h.L x)) (𝓝 tip) (𝓝 (origin,0)) :=
    continuousAt_fst.tendsto.prodMk_nhds h.L_t
  have hr : Tendsto (fun x : Family => (x.1.flip,h.R x)) (𝓝 tip) (𝓝 (rightP,1)) :=
    flip.prodMk_nhds h.R_t
  filter_upwards [hl.eventually (h.left.near le_rfl),hr.eventually (h.right.near zero_le_one),
    h.feasible,continuousAt_fst.eventually h.ready,h.f.flight,h.launch_t.eventually h.g.move,
    h.f.smooth.continuousAt.eventually (lt_mem_nhds h.f.positive),
    h.R_t.eventually (lt_mem_nhds one_pos)] with x hl hr hi hp hf hg hu hv hx
  have hm := hx.1
  have hw := h.live_pos hx
  have ha := hi hx.2
  obtain ⟨h₀,h₁,h₂⟩ := hp.actual h.scale hm ha
  exact ⟨⟨hl hm (mul_pos hw hu) _ (h₁.join (hf hm hw).1),
    hr hm hv _ (h₂.join (hg hm))⟩,h₀,hp.decreasing h.scale hm ha⟩

lemma hit : ∀ᶠ x in 𝓝 tip, 0 < x.1.m → 0 < x.2 → (x.1.actual c).regular (Equator.top c x) →
    ∃ w, h.live (x.1,w) ∧ h.Q (x.1,w) = Equator.top c x ∧ w < h.r.U x := by
  have ha := h.ready.self_of_nhds.left
  rw [h.e.edge0] at ha
  filter_upwards [continuousAt_fst.eventually h.ready,h.e.positive h.r.g,
    continuousAt_snd.eventually (gt_mem_nhds ha)] with x hp ht hu hm hs hq
  have he := ht.2.2.2.mpr ⟨hs,(regular h.scale hm hs).mp hq⟩
  obtain ⟨w,hw,he',_,hy⟩ := hp.hit (t := x.2) ⟨he,hu⟩
  exact ⟨w,⟨hm,hw.1.1⟩,he',hy⟩

lemma cover {ι : Type*} {F : Filter ι} {X : ι → Family}
    (ht : Tendsto X F (𝓝 tip))
    (hh : ∀ᶠ i in F, 0 < (X i).1.m ∧ 0 < (X i).2 ∧
      ((X i).1.actual c).regular (Equator.top c (X i))) :
    ∃ Y : ι → Family, Tendsto Y F (𝓝 tip) ∧ ∀ᶠ i in F, h.live (Y i) ∧
      (Y i).1 = (X i).1 ∧ h.Q (Y i) = Equator.top c (X i) := by
  have he : ∀ᶠ i in F, ∃ w, h.live ((X i).1,w) ∧
      h.Q ((X i).1,w) = Equator.top c (X i) ∧ w < h.r.U (X i) :=
    ((ht.eventually h.hit).and hh).mono fun _ hi => hi.1 hi.2.1 hi.2.2.1 hi.2.2.2
  let w (i : ι) := Classical.epsilon fun w => h.live ((X i).1,w) ∧
      h.Q ((X i).1,w) = Equator.top c (X i) ∧ w < h.r.U (X i)
  have hw : ∀ᶠ i in F, h.live ((X i).1,w i) ∧
      h.Q ((X i).1,w i) = Equator.top c (X i) ∧ w i < h.r.U (X i) :=
    he.mono fun _ hi => Classical.epsilon_spec hi
  have hu : Tendsto (fun i => h.r.U (X i)) F (𝓝 0) := by
    simpa only [Function.comp_def,tip,h.r.U0] using (h.r.U_c.continuous.tendsto tip).comp ht
  have hs := tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds (x := (0:ℝ))) hu (hw.mono fun _ hi => (h.live_pos hi.1).le)
    (hw.mono fun _ hi => hi.2.2.le)
  exact ⟨fun i => ((X i).1,w i),ht.fst_nhds.prodMk_nhds hs,hw.mono fun _ hi =>
    ⟨hi.1,rfl,hi.2.1⟩⟩

end Pair
end CrossZero.UpperArc.Corner
