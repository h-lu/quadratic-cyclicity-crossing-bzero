module

public import CrossZero.PathCut

@[expose] public section

/-! Multiplicity of a finite collection and deletion of a prescribed
root. A budget of two detects a genuine quadratic contact. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.Transition
variable {a b x y z : ℝ} {f : ℝ → ℝ} {S T : Set ℝ} {n : ℕ∞}

def Bound (f : ℝ → ℝ) (S : Set ℝ) (n : ℕ∞) :=
  ∀ s : Finset ℝ, (∀ x ∈ s, x ∈ S ∧ f x = 0) → ∑ x ∈ s, zeroOrder f x ≤ n

lemma order_minus (f : ℝ → ℝ) (x : ℝ) : zeroOrder (-f) x = zeroOrder f x := by
  apply ENat.eq_of_forall_natCast_le_iff
  intro n
  simp only [le_zeroOrder,iteratedDeriv_neg,neg_eq_zero]

lemma order2 (h : f x = 0) (hd : deriv f x = 0) : 2 ≤ zeroOrder f x := by
  rw [zeroOrder_deriv h]
  exact (show (2:ℕ∞) = 1+1 by norm_num).trans_le (add_le_add_left
    (one_le_zeroOrder.mpr hd) _)

lemma order_simple (h : f x = 0) (hd : deriv f x ≠ 0) : zeroOrder f x = 1 :=
  le_antisymm (order_one_bound hd) (one_le_zeroOrder.mpr h)

namespace Bound

lemma mono (h : Bound f S n) (ht : T ⊆ S) : Bound f T n :=
  fun s hs => h s fun _ hx => ⟨ht (hs _ hx).1,(hs _ hx).2⟩

lemma neg (h : Bound f S n) : Bound (-f) S n := by
  intro s hs
  simp only [Pi.neg_apply,neg_eq_zero] at hs
  simp only [order_minus]
  exact h s hs

lemma single (h : Bound f S n) (hx : x ∈ S) (he : f x = 0) : zeroOrder f x ≤ n := by
  simpa using h {x} (by simpa using And.intro hx he)

lemma remove (h : Bound f S (n+1)) (hx : x ∈ S) (he : f x = 0) :
    Bound f (S \ {x}) n := by
  classical
  intro s hs
  have hn : x ∉ s := fun h => (hs x h).1.2 rfl
  have hh := h (insert x s) (by
    intro y hy
    rcases Finset.mem_insert.mp hy with h|h
    · subst y;exact ⟨hx,he⟩
    exact ⟨(hs _ h).1.1,(hs _ h).2⟩)
  rw [Finset.sum_insert hn,add_comm] at hh
  exact (ENat.add_le_add_iff_right (by simp : (1:ℕ∞) ≠ ⊤)).mp
    ((add_le_add_right (one_le_zeroOrder.mpr he) _).trans hh)

lemma remove₃ (h : Bound f S 3) (hx : x ∈ S) (he : f x = 0) :
    Bound f (S \ {x}) 2 :=
  (show Bound f S (2+1) by norm_num;exact h).remove hx he

lemma remove₂ (h : Bound f S 2) (hx : x ∈ S) (he : f x = 0) :
    Bound f (S \ {x}) 1 :=
  (show Bound f S (1+1) by norm_num;exact h).remove hx he

lemma simple (h : Bound f S 1) (hx : x ∈ S) (he : f x = 0) : deriv f x ≠ 0 :=
  fun hd => (by norm_num : ¬ (2:ℕ∞) ≤ 1) ((order2 he hd).trans (h.single hx he))

lemma unique (h : Bound f S 1) (hx : x ∈ S) (he : f x = 0)
    (hy : y ∈ S) (hz : f y = 0) : y = x := by
  by_contra hn
  have h₀ : Bound f S (0+1) := by simpa
  have hh := (h₀.remove hx he).single (x := y) ⟨hy,hn⟩ hz
  exact (by norm_num : ¬ (1:ℕ∞) ≤ 0) ((one_le_zeroOrder.mpr hz).trans hh)

lemma double (h : Bound f S 2) (hx : x ∈ S) (he : f x = 0) (hd : deriv f x = 0) :
    zeroOrder f x = 2 ∧ deriv (deriv f) x ≠ 0 ∧ ∀ y ∈ S, f y = 0 → y = x := by
  have hu := h.single hx he
  refine ⟨le_antisymm hu (order2 he hd),?_,?_⟩
  · intro hh
    rw [zeroOrder_deriv he] at hu
    exact (by norm_num : ¬ (2:ℕ∞)+1 ≤ 2) ((add_le_add_left (order2 hd hh) _).trans hu)
  intro y hy hz
  by_contra hn
  exact (h.remove₂ hy hz).simple ⟨hx,Ne.symm hn⟩ he hd

end Bound
end CrossZero.Transition
