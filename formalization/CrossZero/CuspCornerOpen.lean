module

public import CrossZero.CuspCornerFeet

@[expose] public section

/-! The open side at a regular limit and along inward cuts from
a stop. Positivity of the other side at the cut follows by comparison. -/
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

lemma time_t (z : Zoom) : Tendsto (atTime z) (𝓝[>] z.2.2) (𝓝 z) :=
  tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds nhdsWithin_le_nhds)

structure CornerSides (h : Pair W c v) (z : Zoom) : Prop where
  bound : CornerBoundary h z
  feet : CornerFeet h z
  positive : z.2.1.k < 0 → 0 < h.edgeValue z ∨ 0 < h.ρ z

namespace CornerSides
variable (s : CornerSides h z)
include s

lemma live (hl : h.edgeTime z < z.2.2) : h.live (zoom z) :=
  ⟨s.feet.gentle.mass,max_lt s.bound.pos hl⟩

lemma one (hl : h.edgeTime z < z.2.2) (hc : CornerCheck h z) :
    ClearPath b c ((zoom z).1,h.L (zoom z)) ∨
    ClearPath b c ((zoom z).1.flip,cornerR h (UpperArc.swap (zoom z))) := by
  rw [cornerR_swap]
  apply s.feet.gentle.one hc.gates.left.sign hc.gates.right.sign
  intro hg
  have hp := s.bound.lower hg
  obtain ⟨hi,hj⟩ := s.feet.margins.self_of_nhds (s.live hl)
  rcases s.positive (s.bound.sign hp) with hv|hv
  · rw [End.edge,max_eq_right (show 0 ≤ h.e.τ (zoom z).1 from hp.le)] at hi
    exact Or.inl ⟨_,s.feet.pos hp,hi,(s.feet.left hp hv).le⟩
  exact Or.inr ⟨_,s.feet.other,hj,(s.feet.right hv).le⟩

lemma stopped (he : z.2.2 = h.edgeTime z) : h.edgeValue z = 0 ∧ 0 < h.ρ z := by
  have hp := he ▸ s.bound.pos
  have hi : h.edgeValue z = 0 := by
    rw [Pair.edgeValue,← he];exact s.bound.stop he
  exact ⟨hi,(s.positive (s.bound.sign hp)).resolve_left hi.not_gt⟩

lemma edge (he : z.2.2 = h.edgeTime z) : h.e.edge (zoom z).1 = z.2.2 :=
  (max_eq_right (he ▸ s.bound.pos.le : 0 ≤ h.edgeTime z)).trans he.symm

lemma inward (he : z.2.2 = h.edgeTime z) :
    ∀ᶠ t in 𝓝[>] z.2.2, ClearPath b c ((zoom z).1.flip,h.R ((zoom z).1,t)) := by
  have hp : 0 < h.edgeTime z := he ▸ s.bound.pos
  have ht := ((zoom_c (s := 1)).continuous.tendsto z).comp (time_t z)
  filter_upwards [ht.eventually s.feet.margins,self_mem_nhdsWithin] with t hi hu
  have hl : h.live ((zoom z).1,t) := ⟨s.feet.gentle.mass,(s.edge he).trans_lt hu⟩
  obtain ⟨hv,hr⟩ := s.stopped he
  exact s.feet.gentle.second (s.feet.pos hp) s.feet.other (hi hl).2 (s.feet.range hp).le
    (s.feet.stop hp hv) (s.feet.right hr)

end CornerSides
end CrossZero.Cusp
