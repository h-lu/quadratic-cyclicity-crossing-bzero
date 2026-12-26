module

public import CrossZero.CuspCornerProbe

@[expose] public section

/-! Strictly earlier large turns between a stationary turn and a
fixed inward cut are in the true open component of the return. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Cusp
open Horizontal UpperArc UpperArc.Corner
variable {K : Set BasePoint} {N : ℕ} {b : Chart K (8+1)} {W : Weight b (N+1)}
  {p : Settings} {c a k v r θ t y l : ℝ} {z : Zoom} {x : Foot}
  {ι : Type*} {F : Filter ι} {Z : ι → Zoom} {T : ι → ℝ}
  {h : Pair W c v}
variable {U : Ultrafilter Record} {V : Record → Ultrafilter Record}
  {w : Record} {I : Filter Record} {A : Record → Zoom} {M : ℝ}
open Peak (atTime)

open Peak (Inside sampled_lim inside_time inside_interval)

variable {ε : ℝ}
structure CornerBand (h : Pair W c v) (z : Zoom) (M ε : ℝ) : Prop where
  band : h.Band z ε
  tests : ∀ t ∈ h.range z ε, CornerCheck h (atTime z t) ∧ M < h.level z t

lemma corner_band (h : Pair W c v) (hd : p.δ = 0) (hk : p.k = 0) (ha : p.a = 1) (M : ℝ) :
    ∃ ε > 0, ∀ᶠ z in 𝓝 ((0:ℝ),p,(0:ℝ)), 0 < z.1 → 0 < (zoom z).1.m → CornerBand h z M ε := by
  have ht := Pair.zoom_t hd hk ha
  have hs := sampled_lim (show Tendsto id (𝓝 ((0:ℝ),p,(0:ℝ))) (𝓝 ((0:ℝ),p,(0:ℝ))) from tendsto_id)
  have hh : ∀ᶠ u in Inside (𝓝 ((0:ℝ),p,(0:ℝ))), h.live (zoom (atTime u.1 u.2)) →
      CornerCheck h (atTime u.1 u.2) ∧ M < h.level u.1 u.2 ∧
      h.moving (zoom (atTime u.1 u.2)) ∧
      (UpperArc.field c u.1).regular (h.level u.1 u.2) := by
    filter_upwards [hs.eventually (corner_check h hd hk ha),hs.eventually (ht.eventually
      (h.high M)),hs.eventually (ht.eventually h.motion),hs.eventually (ht.eventually h.gates)]
      with u hu hv hm hg he
    refine ⟨hu he,hv he,hm he,?_⟩
    rw [← actual_zoom];exact (hg he).2.1
  obtain ⟨ε,he,hh⟩ := inside_interval hh
  refine ⟨ε,he,?_⟩
  filter_upwards [hh] with z hi hp hm
  have hu (t) (ht : t ∈ h.range z ε) :=
    hi t ⟨(le_max_left ..).trans_lt ht.1,ht.2⟩ ⟨hm,ht.1⟩
  exact ⟨⟨hp,hm,fun t ht => (hu t ht).2.2.1,fun t ht => (hu t ht).2.2.2⟩,
    fun t ht => ⟨(hu t ht).1,(hu t ht).2.1⟩⟩

lemma CornerBand.prior {u : Record} (hb : CornerBand h z M ε)
    (ha : CornerPoint h z u.1 (level u)) (ht : t < ε) (hl : z.2.2 < t) :
    Prior c h.Q M u (atTime z t) ∧
      Probe W c v h.L (cornerR h) h.lrate (cornerRate h) h.Q (atTime z t) := by
  have hi : z.2.2 ∈ h.range z ε := ⟨ha.state.valid.1.2.2,hl.trans ht⟩
  have hj : t ∈ h.range z ε := ⟨hi.1.trans hl,ht⟩
  have hh := hb.tests t hj
  have hd := hb.band.anti hi hj hl
  have hc : ContinuousOn (h.level z) (Icc z.2.2 t) := fun _ hy =>
    (hb.band.diff (Icc_subset_Ioo hi.1 ht hy)).continuousAt.continuousWithinAt
  have hs : OpenSpan (UpperArc.field c z) (h.level z t) (h.level z z.2.2) := by
    refine ⟨hd.le,fun Q hQ => ?_⟩
    obtain ⟨r,hr,rfl⟩ := intermediate_value_Icc' hl.le hc hQ
    exact hb.band.open_interval hi hj ha.state.valid.2.passes _ hr
  have he : h.level z z.2.2 = level u := ha.height
  rw [ha.field,he] at hs
  exact ⟨⟨ha.field,hh.2,hd.trans_eq he,hs⟩,hh.1.probe⟩

lemma corner_earlier [NeBot I] (s : Inner I A w z M)
    (hb : CornerBand h z M ε)
    (he : ∀ᶠ u in I, CornerPoint h (A u) u.1 (level u) ∧ CornerBand h (A u) M ε)
    (ht : t ∈ h.range z ε) (hl : z.2.2 < t)
    (hr : ClearPath b c ((zoom z).1.flip,h.R ((zoom z).1,t))) :
    h.valid (atTime z t) ∧ 0 ≤ (UpperArc.field c z).D 1 (h.level z t) := by
  have hh := s.prior_limit (t := t) (hb.tests t ht).1.probe
    (by
      filter_upwards [he,s.index.snd_nhds.snd_nhds.eventually (gt_mem_nhds hl)] with u hu hv
      exact hu.2.prior hu.1 ht.2 hv) (by rw [cornerR_swap];exact hr)
  exact ⟨⟨⟨hb.band.scale,hb.band.height,ht.1⟩,hh.1⟩,hh.2⟩

end CrossZero.Cusp
