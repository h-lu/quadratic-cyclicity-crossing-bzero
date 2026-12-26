module

public import CrossZero.CuspPeakWall

@[expose] public section

/-! The endpoint weights and the true inlet speeds have the same
sign. The positive ramified increments move both feet strictly inward. -/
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

def terminal (f : Shot w c v a J) (z : Zoom) := f.f.star (zoom z).1

structure PeakSide (f : Shot w c v a J) (z : Zoom) : Prop where
  pos : 0 < terminal f z
  range : (zoom z).1.m*terminal f z < 1
  sign : 0 < f.endpoint z ↔ 0 < b.speedIn c ((zoom z).1,terminal f z)
  zero : f.endpoint z = 0 ↔ b.speedIn c ((zoom z).1,terminal f z) = 0
  increase : 0 < z.2.2 → terminal f z < f.L (zoom z)
  inward : z.2.2 = 0 → ∀ᶠ t in 𝓝[>] (0:ℝ), terminal f z < f.L ((zoom z).1,t)

lemma peak_side (hd : p.δ = 0) (hk : p.k = -1) (f : Shot w c v p.a J) :
    ∀ᶠ z in 𝓝 ((0:ℝ),p,(0:ℝ)), 0 < z.1 → 0 < z.2.1.m → PeakSide f z := by
  have ht := (zoom_c (s := 1)).continuous.tendsto ((0:ℝ),p,(0:ℝ))
  rw [Shot.zoom0 hd hk] at ht
  have hs : Station w c v p.a p.k := by rw [hk];exact shot_station f
  have hy : Tendsto (terminal f) (𝓝 (0,p,0)) (𝓝 (pos (-p.a))) := by
    rw [← f.f.star0];exact f.f.star_c.continuousAt.tendsto.comp ht.fst_nhds
  have hz : Tendsto f.starY (𝓝 (0,p,0)) (𝓝 (0,p,pos (-p.a))) :=
    continuousAt_fst.tendsto.prodMk_nhds (continuousAt_snd.fst.tendsto.prodMk_nhds hy)
  filter_upwards [hy.eventually (lt_mem_nhds (pos_pos _)),
    hz.eventually (inlet_sign hs hd (pos_pos _).le),ht.eventually
      (eventually_eventually_nhds.mpr (f.f.smooth.continuousAt.eventually
        (lt_mem_nhds f.f.positive)))] with z hu hh ha hr hm
  obtain ⟨h₁,h₂,h₃⟩ := hh hr hm hu
  rw [largeEntry_eq] at h₃
  refine ⟨hu,h₃,h₁,h₂,fun hp => ?_,fun he => ?_⟩
  · exact lt_add_of_pos_right _ (mul_pos (f.weight_pos (x := zoom z) hp) ha.self_of_nhds)
  have hv : Tendsto (fun t => ((zoom z).1,t)) (𝓝[>] 0) (𝓝 (zoom z)) := by
    have hu : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 (zoom z).2) := by
      rw [show (zoom z).2 = 0 from he]; exact nhdsWithin_le_nhds
    exact tendsto_const_nhds.prodMk_nhds hu
  filter_upwards [hv.eventually ha,self_mem_nhdsWithin] with t ht ht'
  exact lt_add_of_pos_right _ (mul_pos (f.weight_pos (x := ((zoom z).1,t)) ht') ht)

def SideCondition (f : Shot w c v a J) (g : Shot w c v (-a) J) (z : Zoom) :=
  PeakSide f z ∧ PeakSide g (revZ z) ∧ Gentle b c (zoom z).1 ∧
    (0 < f.endpoint z ∨ 0 < g.endpoint (revZ z))

lemma SideCondition.one (h : SideCondition f g z) (ht : 0 < z.2.2) :
    f.openAt (zoom z) ∨ g.openAt (UpperArc.swap (zoom z)) := by
  obtain ⟨hl,hr,hs,hp⟩ := h
  rw [← revZ_zoom]
  have hi := hl.increase ht
  have hj := hr.increase ht
  have h₁ : (zoom (revZ z)).1 = (zoom z).1.flip := congrArg Prod.fst (revZ_zoom z)
  unfold Shot.openAt
  rw [h₁]
  apply hs.one (hl.pos.trans hi) (hr.pos.trans hj)
  intro _
  rcases hp with hp|hp
  · exact Or.inl ⟨_,hl.pos,hi,(hl.sign.mp hp).le⟩
  have h₂ := hr.sign.mp hp
  rw [h₁] at h₂
  exact Or.inr ⟨_,hr.pos,hj,h₂.le⟩

lemma SideCondition.inward (h : SideCondition f g z) (hz : z.2.2 = 0)
    (he : f.endpoint z = 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), g.openAt (UpperArc.swap (zoom (atTime z t))) := by
  obtain ⟨hl,hr,hs,hp⟩ := h
  have hv := hr.sign.mp (hp.resolve_left he.not_gt)
  filter_upwards [hr.inward hz] with t ht
  rw [revZ_zoom] at hv ht
  exact hs.second hl.pos hr.pos ht hl.range.le (hl.zero.mp he) hv

end CrossZero.Cusp
