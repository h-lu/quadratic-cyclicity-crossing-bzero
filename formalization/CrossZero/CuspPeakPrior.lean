module

public import CrossZero.CuspPeakProbe

@[expose] public section

/-! A common inward interval for the true high turns approaching a
finite saddle. The earlier comparisons survive the inner limit. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Cusp
open Horizontal UpperArc UpperArc.Peak
variable {B₀ : ℝ} {N J : ℕ} {b : Chart (outer B₀) (8+1)} {w : Weight b (N+1)}
  {p : Settings} {c a k v r j : ℝ} {z : Zoom}
  {ι : Type*} {F : Filter ι} {Z : ι → Zoom} {T ρ : ι → ℝ}
  {f : Shot w c v a J} {g : Shot w c v (-a) J}
variable {U : Ultrafilter Record} {V : Record → Ultrafilter Record}
  {w₀ : Record} {I : Filter Record} {A : Record → Zoom} {M t y : ℝ}

variable {ε : ℝ}

def PeakBand (f : Shot w c v a J) (g : Shot w c v (-a) J) (M ε : ℝ) (z : Zoom) :=
  ∀ t ∈ Ioo (0:ℝ) ε, PeakCheck f g (atTime z t) ∧ M < atQ f z t

lemma peak_band (hd : p.δ = 0) (hk : p.k = -1) (f : Shot w c v p.a J)
    (g : Shot w c v (-p.a) J) (M : ℝ) :
    ∃ ε > 0, ∀ᶠ z in 𝓝 ((0:ℝ),p,(0:ℝ)), 0 < (zoom z).1.m → PeakBand f g M ε z := by
  have ht := (zoom_c (s := 1)).continuous.tendsto ((0:ℝ),p,(0:ℝ))
  rw [Shot.zoom0 hd hk] at ht
  have hs := sampled_lim (show Tendsto id (𝓝 ((0:ℝ),p,(0:ℝ))) (𝓝 ((0:ℝ),p,(0:ℝ))) from tendsto_id)
  have hh : ∀ᶠ u in Inside (𝓝 ((0:ℝ),p,(0:ℝ))), 0 < (zoom u.1).1.m →
      PeakCheck f g (atTime u.1 u.2) ∧ M < atQ f u.1 u.2 := by
    filter_upwards [hs.eventually (peak_check hd hk f g),hs.eventually
      (ht.eventually (Peak.open_near f g M)),inside_time] with u hu hv he hm
    exact ⟨hu hm he,(hv hm he).1⟩
  obtain ⟨ε,he,hh⟩ := inside_interval hh
  exact ⟨ε,he,hh.mono fun _ hi hm t ht => hi t ht hm⟩

lemma PeakBand.prior {u : Record} (h : PeakBand f g M ε z)
    (ha : PeakPoint f g z u.1 (level u)) (ht : t ∈ Ioo 0 ε) (hl : z.2.2 < t) :
    Prior c f.top M u (atTime z t) ∧ Probe w c v f.L g.L f.speed g.speed f.top (atTime z t) := by
  have hu : 0 < z.2.2 := ha.both.left.good.time
  have hq : atQ f z z.2.2 = level u := ha.height
  have hp : (UpperArc.field c z).passes (atQ f z z.2.2) := by
    rw [← actual_zoom]; exact ha.both.passes'
  have hr (s : ℝ) (hs : s ∈ Icc z.2.2 t) : Region f g z s := by
    have H := (h s ⟨hu.trans_le hs.1,hs.2.trans_lt ht.2⟩).1.region
    exact ⟨H.left,H.right,H.actual,H.openAt,H.tail,H.smooth⟩
  have hd := peak_time_strict f (z := z) ha.both.left.good.valid.ready.ratio hu hl
  have hh : OpenSpan (UpperArc.field c z) (atQ f z t) (atQ f z z.2.2) :=
    ⟨hd.le,Region.span hl.le hr hp⟩
  rw [ha.field,hq] at hh
  exact ⟨⟨ha.field,(h t ht).2,hd.trans_eq hq,hh⟩,(h t ht).1.probe⟩

lemma peak_earlier [NeBot I] (s : Inner I A w₀ z M)
    (h₀ : z.2.2 = 0) (hb : PeakBand f g M ε z)
    (he : ∀ᶠ u in I, PeakPoint f g (A u) u.1 (level u) ∧ PeakBand f g M ε (A u))
    (ht : t ∈ Ioo 0 ε) (hr : g.openAt (UpperArc.swap (zoom (atTime z t)))) :
    Both f g (zoom (atTime z t)) ∧ 0 ≤ (UpperArc.field c z).D 1 (atQ f z t) := by
  have hl := s.index.snd_nhds.snd_nhds
  rw [h₀] at hl
  have hh := s.prior_limit (t := t) (hb t ht).1.probe
    (by
      filter_upwards [he,hl.eventually (gt_mem_nhds ht.1)] with u hu hv
      exact hu.2.prior hu.1 ht hv) hr
  exact ⟨(hb t ht).1.region.actual.mp hh.1.passes,hh.2⟩

end CrossZero.Cusp
