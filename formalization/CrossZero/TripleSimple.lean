module

public import CrossZero.TripleOverlap
public import CrossZero.PathCounts
public import CrossZero.PathOrder

@[expose] public section

/-! Three disjoint sign changes exhaust the multiplicity budget.
The field does not change between the three intermediate values. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.Realization
open UpperArc Mixed
variable {ι : Type*} {F : Filter ι} {U : Ultrafilter ι} {P : ι → Params}
    {h u L : ι → ℝ} {a β γ m C K Q d M R ε : ℝ} {p : Params}

open Transition
variable {x y z T : ℝ}

lemma simple_third {S : Set ℝ} (h : Bound p.f S 3)
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (he : p.f x = 0) (hf : p.f y = 0) (hg : p.f z = 0)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (ho : p.openTurn z) : p.D 1 z ≠ 0 := by
  have hh := ((h.remove₃ hx he).remove₂ (x := y) ⟨hy,hxy.symm⟩ hf)
  exact mt (ho.critical_iff one_ne_zero).mpr (hh.simple ⟨⟨hz,hxz.symm⟩,hyz.symm⟩ hg)

lemma three_simple (hc : Counts p T 1) (h : High p M) (hm : T ≤ M)
    (h₁ : M < x) (h₂ : x < y) (h₃ : y < z)
    (hx : p.root x) (hy : p.root y) (hz : p.root z) :
    p.SimpleShots 3 M := by
  let S := {u | M < u ∧ p.openTurn u}
  have hb : Bound p.f S 3 := by
    intro s hs
    exact hc.all s fun t ht =>
      ⟨hm.trans_lt (hs t ht).1.1,(hs t ht).1.2.1,(hs t ht).1.2.passes,(hs t ht).2⟩
  have h₄ := h₁.trans h₂
  have h₅ := h₄.trans h₃
  have h₆ := h₂.trans h₃
  have ha : x ∈ S := ⟨h₁,h.2.2 x h₁.le hx.1⟩
  have hh : y ∈ S := ⟨h₄,h.2.2 y h₄.le hy.1⟩
  have hu : z ∈ S := ⟨h₅,h.2.2 z h₅.le hz.1⟩
  have hs : StrictMono ![x,y,z] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [Fin.lt_def] at hij <;> first | exact h₂ | exact h₃ | exact h₆
  refine ⟨_,hs.injective,?_⟩
  intro i
  fin_cases i
  · exact ⟨h₁,hx,simple_third hb hh hu ha hy.2.2 hz.2.2 hx.2.2
      h₃.ne h₂.ne' h₆.ne' ha.2⟩
  · exact ⟨h₄,hy,simple_third hb ha hu hh hx.2.2 hz.2.2 hy.2.2
      h₆.ne h₂.ne h₃.ne' hh.2⟩
  exact ⟨h₅,hz,simple_third hb ha hh hu hx.2.2 hy.2.2 hz.2.2
    h₂.ne h₆.ne h₃.ne hu.2⟩

lemma four_signs (hc : Counts p T 1) (h : High p M) (hm : T ≤ M)
    (hL : M < R) {u : ℝ} (hu : R < u)
    (h₁ : 0 < p.f M) (h₂ : p.f R < 0) (hs : OuterSigns p u) :
    p.SimpleShots 3 M := by
  obtain ⟨v,hv,w,hw,ho,hp,hf,hg⟩ := hs
  have hR := h.span le_rfl ho.1 R ⟨hL.le,hu.le.trans hv⟩
  obtain ⟨x,hx,hx'⟩ := h.cross le_rfl hR.1 hL.le (mul_neg_of_pos_of_neg h₁ h₂)
  obtain ⟨y,hy,hy'⟩ := h.cross hL.le ho.1 (hu.le.trans hv) (mul_neg_of_neg_of_pos h₂ hf)
  obtain ⟨z,hz,hz'⟩ := h.cross ((hL.trans hu).le.trans hv) hp.1 hw.le
    (mul_neg_of_pos_of_neg hf hg)
  exact three_simple hc h hm hx.1 (hx.2.trans hy.1) (hy.2.trans hz.1) hx' hy' hz'

end CrossZero.Realization
