module

public import CrossZero.CornerOuterTail

@[expose] public section

/-! Full last-zero property when the lower scale dominates
the tilt. The concluding statement is in physical heights. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc
open Horizontal Saddle
variable {ι : Type*} {F : Filter ι} {P : ι → Params} {h u L x : ι → ℝ}
    {a k T c v M m β γ : ℝ} {Z : ι → Zoom}
open Corner
namespace Escape
variable (s : Escape F P h x 1 0)
include s

theorem corner_outer (q : FarScale F P h L β)
    (ho : ∀ᶠ i in F, OpenSpan (P i) (x i) (u i))
    (hz : ∀ᶠ i in F, (P i).D 1 (x i) = 0) :
    ∀ᶠ i in F, CriticalLast ((P i).D 1) (P i).signedPhase (u i) (x i) := by
  obtain ⟨M,_,b,W,he⟩ := sectors 0
  obtain ⟨c,_,hc⟩ := he.exists
  obtain ⟨v,⟨g⟩⟩ := hc.exists
  let Z := Peak.family c L h P
  have hr : Peak.Represents F P h c Z := Peak.represents g.scale q.pos
  have ht := s.scale_limit c q.small q.ratio q.slow
    (tendsto_const_nhds.congr' (q.unit.mono fun _ hi => hi.symm))
  have ha : ∀ᶠ y in Peak.Inside F, g.valid (Peak.sampled Z y) → g.outerRow (Peak.sampled Z y) :=
    (Peak.sampled_lim ht).eventually
      (g.outer (p := ((0,1),(0,β),(1,0))) rfl rfl rfl rfl rfl)
  obtain ⟨ε,hb,hf⟩ := ((g.covered s hr ho).and (Pair.all_small ha)).exists
  filter_upwards [hb,hf,ho,hz,s.far_phase le_rfl q,s.tilt.eventually (lt_mem_nhds one_pos),s.pos]
      with i hi hh hu hz hB hα hp
  obtain ⟨hb,hm,he⟩ := hi
  have hs : 0 < (P i).signedPhase :=
    mul_pos (((div_pos_iff.mp hα).resolve_right (fun h => h.2.not_ge hp.le)).1) (sub_pos.mpr hB)
  rw [← he] at hs hu hz ⊢
  exact hb.outer_tail hm hs hu hz hh

end Escape
end CrossZero.UpperArc
