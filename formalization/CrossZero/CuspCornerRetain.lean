module

public import CrossZero.CuspCornerWall

@[expose] public section

/-! At the moving root a stop would give incompatible inequalities
on every sufficiently close inward cut. Thus the limit stays interior. -/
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

variable {ε : ℝ}

lemma corner_retain [NeBot I] (s : Inner I A w z M)
    (k₀ : Fixed c w z) (h₀ : CornerSides h z)
    (hb : CornerBand h z M ε)
    (he : ∀ᶠ u in I, CornerPoint h (A u) u.1 (level u) ∧ CornerBand h (A u) M ε ∧
      (A u).2.2 < ε) (ht : z.2.2 < ε)
    (hw : CornerSides h z → z.2.2 = h.edgeTime z → CornerWall h z) : Retained w := by
  rcases h₀.bound.le.eq_or_lt with hz|hp
  · obtain ⟨η,hη,hq⟩ := hw h₀ hz.symm
    exfalso
    apply log_wall (f := cornerD h z) (a := z.2.2) hη
    filter_upwards [h₀.inward hz.symm,hq,Ioo_mem_nhdsGT ht] with t hr hq ht'
    have hu : t ∈ h.range z ε := by rw [Pair.range,h₀.edge hz.symm];exact ht'
    obtain ⟨hh,hd⟩ := corner_earlier s hb (he.mono fun _ hi => ⟨hi.1,hi.2.1⟩) hu ht'.1 hr
    refine ⟨?_,hq hh⟩
    rw [cornerD,Function.comp_apply,Params.D_factor]
    exact mul_nonneg (sq_nonneg _) hd
  have hh := (hb.tests _ ⟨(h₀.live hp).2,ht⟩).1
  refine s.probe_limit hh.probe hh.top k₀.field ?_ (h₀.one hp hh)
  filter_upwards [he] with u ⟨hi,hj,hk⟩
  exact ⟨hi.height,hi.field,(hj.tests _ ⟨hi.state.valid.1.2.2,hk⟩).1.probe⟩

end CrossZero.Cusp
