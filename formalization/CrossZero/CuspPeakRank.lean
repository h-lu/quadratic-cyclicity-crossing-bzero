module

public import CrossZero.CuspSizes

@[expose] public section

/-! Transfer of the rank test to every triple-root family with a
finite upper saddle, on either bottom scale. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Cusp
open Horizontal UpperArc UpperArc.Peak
variable {M : ℝ} {N J : ℕ} {b : Chart (outer M) (8+1)} {w : Weight b (N+1)}
  {p : Settings} {c a k v r j : ℝ} {z : Zoom}
  {ι : Type*} {F : Filter ι} {Z : ι → Zoom} {T ρ : ι → ℝ}
  {f : Shot w c v a J} {g : Shot w c v (-a) J}
variable {P : ι → Params} {h L u : ι → ℝ} {m β γ : ℝ} {V : Ultrafilter ι}

def peakPoint (f : Shot w c v a J) (L h : ι → ℝ) (P : ι → Params) (u : ι → ℝ) (i : ι) :=
  atTime (family c L h P i) (clock f h P u i)

structure PeakPoint (f : Shot w c v a J) (g : Shot w c v (-a) J)
    (z : Zoom) (P : Params) (u : ℝ) : Prop where
  pos : 0 < z.1
  both : Both f g (zoom z)
  field : UpperArc.field c z = P
  height : f.top (zoom z) = u
  num : numerator f g z = 0

lemma Batch.peak_points (s : Batch F P u) (e : Limit F P h u a) (q : Sizes F P h L m β γ)
    (f : Shot w c v a J) (g : Shot w c v (-a) J) :
    ∀ᶠ i in F, PeakPoint f g (peakPoint f L h P u i) (P i) (u i) := by
  have hr : Represents F P h c (family c L h P) := represents f.exit.scale q.pos
  have hs : Represents F P h c (peakPoint f L h P u) := hr
  have ht : Tendsto (zoom ∘ peakPoint f L h P u) F (𝓝 (ref a,0)) := by
    apply (e.coord_limit f).congr'
    filter_upwards [hr] with i hi
    exact Prod.ext hi.2.symm rfl
  filter_upwards [ht.eventually (both_near f g),s.triple,hs.laws f.exit.scale e.pos,
    e.endpoint f hr (s.passes.mono fun _ hi => hi.1)] with i hi hq ⟨hp,hm,hP,_⟩ ⟨hu,hQ⟩
  let z := peakPoint f L h P u i
  have he : f.top (zoom z) = u i := hQ
  have hb : Both f g (zoom z) := by
    apply (hi hm hu).1.mp
    change ((zoom z).1.actual c).passes (f.top (zoom z))
    rw [actual_zoom,hP,he]
    exact hq.1.passes
  refine ⟨hp,hb,hP,he,?_⟩
  obtain ⟨d,hd,hv⟩ := hb.numerator_sign hp
  rw [hP,he,(hq.scaled _).2] at hv
  exact (mul_eq_zero.mp hv.symm).resolve_left hd.ne'

lemma Batch.rank_peak (s : Batch (V : Filter ι) P u)
    (e : Limit (V : Filter ι) P h u a) :
    ∀ᶠ i in (V : Filter ι), Rank (base (P i)) (vars (P i) (u i)) := by
  obtain ⟨L,m,β,γ,q⟩ := s.sizes (Or.inl ⟨a,e⟩)
  obtain ⟨_,_,_,_,hp⟩ := pair a 0
  obtain ⟨c,hc⟩ := hp.exists
  obtain ⟨_,hj⟩ := hc.exists
  obtain ⟨_,f,g,hm⟩ := hj.exists
  have hr := sampled_ratios (s.peak_ratios e q c) (e.clock_limit f)
  have hs := s.peak_points e q f g
  have hh := peak_rank hr hm (hs.mono fun _ hi => ⟨hi.pos,hi.both⟩) (hs.mono fun _ hi => hi.num)
  filter_upwards [hs,hh] with i hi ht
  rw [← hi.field,← hi.height]
  exact ht

end CrossZero.Cusp
