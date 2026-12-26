module

public import CrossZero.CornerFar

@[expose] public section

/-! Fixed inward cuts lie on the physical open interval even when
the limiting upper polynomial has its root at the endpoint. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Corner
open Horizontal Fiber Saddle
variable {c s t u v a w κ y : ℝ} {p : Settings} {x : Family} {z : Zoom}

variable {K : Set BasePoint} {N : ℕ} {b : Chart K (8+1)}
  {W : Weight b (N+1)} {M : ℝ}
open Peak (atTime)

namespace Pair
variable (h : Pair W c v)
variable {ε l r β γ : ℝ} {ι : Type*} {F : Filter ι}
  {P : ι → Params} {Z : ι → Zoom} {H U X L : ι → ℝ}
open Escape

lemma present_cuts (s : Escape F P H X 1 0) (hz : Peak.Represents F P H c Z)
    (he : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ᶠ i in F, h.Presents (Z i) ε (cut H r i) := by
  have ha := h.ready.self_of_nhds.left
  rw [h.e.edge0] at ha
  have hu : h.r.U tip < ε := by rw [show h.r.U tip = 0 from h.r.U0 _];exact he
  have ht : Tendsto (fun t => (origin,t)) (𝓝[>] (0:ℝ)) (𝓝 tip) :=
    tendsto_const_nhds.prodMk_nhds nhdsWithin_le_nhds
  have hp : Tendsto (fun i => (physical c (H i) (P i) 0).1) F (𝓝 origin) := s.chart c
  filter_upwards [ht.eventually (h.r.U_c.continuous.continuousAt.eventually
    (gt_mem_nhds hu)),Ioo_mem_nhdsGT ha] with r hur hr
  have ht' := hp.prodMk_nhds (tendsto_const_nhds (x := r))
  filter_upwards [ht'.eventually (h.r.U_c.continuous.continuousAt.eventually
    (gt_mem_nhds hur)),hp.eventually h.ready,hp.eventually
    (h.e.edge_near.eventually (gt_mem_nhds hr.1)),hz] with i hi hh he hj
  obtain ⟨w,ha,hq,_,hl⟩ := hh.hit (t := r) ⟨he,hr.2⟩
  rw [Presents,range]
  simp only [level,hj.2]
  exact ⟨w,⟨ha.1.1,hl.trans hi⟩,hq.trans (level_eq P h.scale H r)⟩

lemma earlier (s : Escape F P H X 1 0) (r : ℝ) :
    ∀ᶠ i in F, cut H r i ≤ X i := by
  filter_upwards [s.pos,s.height.eventually (eventually_ge_atTop (1/r))] with i hi hh
  exact (div_le_iff₀' (pow_pos hi 2)).mpr hh

lemma Band.connect {h : Pair W c v} (k : h.Band z ε) (hu : h.Interval z ε t u)
    (hr : h.Presents z ε r) (ht : r ≤ t) :
    ∃ l ∈ h.range z ε, ∃ y ∈ h.range z ε, ∃ w ∈ Icc l y,
      h.level z l = u ∧ h.level z w = t ∧ h.level z y = r := by
  obtain ⟨l,hl,w,hw,hu,he,hm⟩ := hu
  obtain ⟨y,hy,hq⟩ := hr
  exact ⟨l,hl,y,hy,w,⟨hm,(k.anti.le_iff_ge hy hw).mp (by rw [hq,he];exact ht)⟩,hu,he,hq⟩

end Pair
end CrossZero.UpperArc.Corner

namespace CrossZero.UpperArc
open Horizontal Saddle Corner
namespace Escape
variable {ι : Type*} {F : Filter ι} {P : ι → Params} {h x u : ι → ℝ}
    (s : Escape F P h x 1 0)
include s

lemma corner_cuts (ho : ∀ᶠ i in F, OpenSpan (P i) (x i) (u i)) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ᶠ i in F, (P i).passes (cut h r i) := by
  obtain ⟨M,_,b,W,he⟩ := sectors 0
  obtain ⟨c,_,hc⟩ := he.exists
  obtain ⟨v,⟨g⟩⟩ := hc.exists
  let Z := Peak.family c h h P
  have hr : Peak.Represents F P h c Z := Peak.represents g.scale s.pos
  obtain ⟨ε,hb,hε⟩ := ((g.covered s hr ho).and self_mem_nhdsWithin).exists
  filter_upwards [g.present_cuts s hr hε] with r hh
  filter_upwards [hb,hh,ho,Pair.earlier s r] with i hi hh hu ht
  obtain ⟨hb,hm,he⟩ := hi
  obtain ⟨l,hl,y,hy,w,hw,hl',_,hy'⟩ := hb.connect hm hh ht
  rw [← he,← hl'] at hu
  rw [← he,← hy']
  exact (hb.open_interval hl hy hu.right.passes y (right_mem_Icc.mpr
    (hw.1.trans hw.2))).passes

end Escape
end CrossZero.UpperArc
