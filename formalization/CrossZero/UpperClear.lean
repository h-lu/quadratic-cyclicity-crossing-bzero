module

public import CrossZero.UpperNumerator

@[expose] public section

/-! Passage of the regular finite upper arcs also excludes earlier
hits of the CLOSED bottom, as required for transverse dependence. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero
variable {X : QuadField} {R : ℝ} {z w : Plane} {γ : ℝ → Plane}

lemma Clear.prepend (h : Clear X w) (hr : 0 < R) (hd : Segment X γ R)
    (h0 : γ 0 = z) (h1 : γ R = w) (hn : ∀ t ∈ Icc 0 R, ¬ ClosedBottom (γ t)) :
    Clear X z := by
  obtain ⟨S,hS,η,he,he₀,hb,hh⟩ := h
  obtain ⟨g,hg,hl,hu⟩ := hd.join he (h1.trans he₀.symm)
  refine ⟨R+S,add_pos hr hS,g,hg,(hl 0 hr.le).trans h0,?_,fun t ht => ?_⟩
  · rw [hu _ (by linarith),add_sub_cancel_left]
    exact hb
  rcases le_or_gt t R with h|h
  · rw [hl _ h];exact hn _ ⟨ht.1,h⟩
  rw [hu _ h.le]
  exact hh _ ⟨(sub_pos.mpr h).le,by linarith [ht.2]⟩

lemma Clear.reflect {p : Params} {Q : ℝ}
    (h : Clear (Saddle.rev p).field (upperTurn (Saddle.rev p).δ Q)) :
    Clear ((-1:ℝ) • p.field) (upperTurn p.δ Q) := by
  obtain ⟨R,hR,γ,hd,h0,hb,hn⟩ := h
  refine ⟨R,hR,Params.reflect ∘ γ,fun t ht => ?_,?_,⟨neg_eq_zero.mpr hb.1,hb.2⟩,
    fun t ht he => hn _ ht ⟨neg_eq_zero.mp he.1,he.2⟩⟩
  · have h' : Segment ((1:ℝ) • (Saddle.rev p).field) γ R := by simpa
    simpa using Saddle.reflect_deriv (p := Saddle.rev p) (σ := 1) (h' _ ht)
  · simp [h0,Params.reflect,upperTurn,Saddle.rev,Params.δ,neg_div]

namespace Horizontal.Ready
variable {n : ℕ} {K : Set BasePoint} {c ε v l : ℝ} {p : Settings} {b : Chart K n}

lemma clear (h : Ready b c p ε) (hl : l ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioc (0:ℝ) ε)
    (ha : allowed b c p l 1) : Clear (p.actual c).field (b.read c p l v) := by
  obtain ⟨T,hT,γ,hd,h0,he,hn⟩ := h.toStrip.passage hl.1 hl.2 hv ha
  have hb := b.amplitude_bounds hv.1 hl.2.le ha
    (fun u hu => lt_trans (by norm_num) (h.decay u ⟨hl.1.le.trans hu.1,hu.2⟩))
  have hf : Clear (p.actual c).field (b.read c p 1 (b.amplitude c p l v 1)) :=
    (h.terminal _ ⟨hb.1,hb.2.trans hv.2⟩).2.2
  exact hf.prepend hT hd h0 he (fun t ht hh => (hn _ ht).ne hh.1)

end Horizontal.Ready

namespace UpperArc
open Horizontal
variable {n N : ℕ} {K : Set BasePoint} {v c a k T : ℝ}
  {b : Chart K (n+1)} {w : Weight b (N+1)} {x : Family}

lemma Side.Live.clear {f : Side w c v a k T} (h : f.Live x) :
    CrossZero.Clear (x.1.actual c).field (turn c x) := by
  have hf := h.good.valid.ready.clear h.good.range f.level h.openAt
  obtain ⟨R,hR,γ,hd,h0,he,hn⟩ := h.good.upper
  exact hf.prepend hR hd h0 he fun t ht hh => by linarith [hn t ht,hh.2]

end UpperArc
end CrossZero
