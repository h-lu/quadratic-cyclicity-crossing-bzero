module

public import CrossZero.TestOrder

@[expose] public section

/-! Counted Rolle on arbitrary finite subsets, with ENat orders.
There is no hypothesis on the total number of zeros of either function. -/

noncomputable section
open Set Filter Topology
namespace CrossZero

variable {f : ℝ → ℝ} {I : Set ℝ}

private lemma rolle_aux (hi : OrdConnected I) (hc : ContinuousOn f I) (s : Finset ℝ)
    (hs : ∀ x ∈ s, x ∈ I ∧ f x = 0) :
    ∃ u : Finset ℝ, (∀ y ∈ u, y ∈ I ∧ ∃ x ∈ s, y ≤ x) ∧
      ∑ x ∈ s, zeroOrder f x ≤ (∑ y ∈ u, zeroOrder (deriv f) y) + 1 := by
  classical
  induction s using Finset.induction_on_max with
  | empty => exact ⟨∅,by simp,by simp⟩
  | insert a s hlt ih =>
    have ha : a ∉ s := fun he => (hlt _ he).false
    have hsa (x) (hx : x ∈ s) := hs x (Finset.mem_insert_of_mem hx)
    obtain ⟨hai,haz⟩ := hs a (Finset.mem_insert_self _ _)
    rw [Finset.sum_insert ha,zeroOrder_deriv haz]
    rcases s.eq_empty_or_nonempty with rfl|hne
    · refine ⟨{a},?_,by simp⟩
      simpa using (show a ∈ I ∧ a ≤ a from ⟨hai,le_rfl⟩)
    obtain ⟨u,hu,hsum⟩ := ih hsa
    let b := s.max' hne
    have hb : b ∈ s := s.max'_mem hne
    have hai' : Icc b a ⊆ I := hi.out (hsa _ hb).1 hai
    obtain ⟨r,hr,he⟩ := exists_deriv_eq_zero (hlt _ hb) (hc.mono hai')
      ((hsa _ hb).2.trans haz.symm)
    have hru : ∀ y ∈ u, y < r := by
      intro y hy
      obtain ⟨x,hx,hle⟩ := (hu y hy).2
      exact (hle.trans (s.le_max' _ hx)).trans_lt hr.1
    have hr' : r ∉ u := fun h => (hru _ h).false
    have ha' : a ∉ insert r u := by
      rw [Finset.mem_insert]
      exact fun h => h.elim hr.2.ne' (fun h' => (hru _ h').not_ge hr.2.le)
    refine ⟨insert a (insert r u),?_,?_⟩
    · intro y hy
      refine ⟨?_,a,Finset.mem_insert_self _ _,?_⟩
      · rcases Finset.mem_insert.mp hy with rfl|hy'
        · exact hai
        rcases Finset.mem_insert.mp hy' with rfl|hy''
        · exact hai' (Ioo_subset_Icc_self hr)
        exact (hu _ hy'').1
      · rcases Finset.mem_insert.mp hy with rfl|hy'
        · exact le_rfl
        rcases Finset.mem_insert.mp hy' with rfl|hy''
        · exact hr.2.le
        exact ((hru _ hy'').trans hr.2).le
    · rw [Finset.sum_insert ha',Finset.sum_insert hr']
      calc
        _ ≤ zeroOrder (deriv f) a + 1 + ((∑ y ∈ u, zeroOrder (deriv f) y) + 1) :=
          add_le_add le_rfl hsum
        _ ≤ _ := by
          rw [← add_assoc,← add_assoc]
          exact add_le_add (add_le_add (add_le_add le_rfl (one_le_zeroOrder.mpr he)) le_rfl) le_rfl

/-- Retain one derivative zero from every gap and all endpoint
contributions. Points of order zero have been removed. -/
theorem counted_rolle (hi : OrdConnected I) (hc : ContinuousOn f I) (s : Finset ℝ)
    (hs : ∀ x ∈ s, x ∈ I ∧ f x = 0) :
    ∃ u : Finset ℝ, (∀ y ∈ u, y ∈ I ∧ deriv f y = 0) ∧
      ∑ x ∈ s, zeroOrder f x ≤ (∑ y ∈ u, zeroOrder (deriv f) y) + 1 := by
  classical
  obtain ⟨v,hv,h⟩ := rolle_aux hi hc s hs
  refine ⟨v.filter (fun y => deriv f y = 0),?_,?_⟩
  · intro y hy
    obtain ⟨hy',he⟩ := Finset.mem_filter.mp hy
    exact ⟨(hv _ hy').1,he⟩
  · refine h.trans_eq (congrArg (· + (1:ℕ∞)) (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm)
    intro y hy hn
    exact zeroOrder_eq_zero.mpr fun e => hn (Finset.mem_filter.mpr ⟨hy,e⟩)

namespace Params
variable {p : Params} {d : ℝ}

/-- Formula (2.13) in counted form, on one common interval in one field. -/
theorem shooting_rolle (hi : OrdConnected I) (ho : ∀ x ∈ I, p.openTurn x) (hd : d ≠ 0)
    (s : Finset ℝ) (hs : ∀ x ∈ s, x ∈ I ∧ p.f x = 0) :
    ∃ u : Finset ℝ, (∀ y ∈ u, y ∈ I ∧ p.D d y = 0) ∧
      ∑ x ∈ s, zeroOrder p.f x ≤ (∑ y ∈ u, zeroOrder (p.D d) y) + 1 := by
  have hc : ContinuousOn p.f I := fun x hx => (ho x hx).f_smooth.continuousAt.continuousWithinAt
  obtain ⟨u,hu,h⟩ := counted_rolle hi hc s hs
  refine ⟨u,fun y hy => ⟨(hu y hy).1,((ho _ (hu _ hy).1).critical_iff hd).mp (hu _ hy).2⟩,?_⟩
  exact h.trans_eq (congrArg (· + (1:ℕ∞))
    (Finset.sum_congr rfl fun y hy => (ho _ (hu _ hy).1).deriv_order hd))

end Params
end CrossZero
