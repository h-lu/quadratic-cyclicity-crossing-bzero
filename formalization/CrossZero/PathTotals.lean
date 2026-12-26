module

public import CrossZero.PathOriginal

@[expose] public section

/-! Weighted count in the fixed tube. The fold contributes two
with respect to the true first return. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Transition
variable {F : ℝ → Params} {L M U : ℝ → Orbit} {D : Orbit} {i j e ρ ξ w t g : ℝ}
namespace Diagram
variable (d : Diagram F ρ ξ e i j L M U D)
include d

lemma order : i < j := d.birth.2.trans d.fold.1

lemma limit_iff (hg : |g| ≤ e) (Γ : Orbit) :
    IsLimitCycle (F g).field Γ ∧ InTube H ρ Γ ↔ Listed i j g (L g) (M g) (U g) D Γ := by
  refine ⟨fun h => (d.exactly g hg Γ).mp ⟨h.1.1,h.2⟩,fun h =>
    ⟨?_,((d.exactly g hg Γ).mpr h).2⟩⟩
  rcases h with rfl|⟨h,rfl⟩|⟨h,rfl⟩|⟨rfl,rfl⟩
  · exact (d.inner.simple _ (abs_le.mp hg)).1
  · exact (d.middle.simple _ ⟨(abs_le.mp hg).1,h⟩).1
  · exact (d.outer.simple _ h).1
  exact d.contact.1

lemma total (hg : |g| ≤ e) (s : Finset Orbit)
    (hs : ∀ Γ, Γ ∈ s ↔ Listed i j g (L g) (M g) (U g) D Γ) :
    N (F g).field H ρ = ∑ Γ ∈ s, limitCycleMultiplicity (F g).field Γ := by
  unfold N cycleMultiplicityIn
  have hh Γ := (hs Γ).trans (d.limit_iff hg Γ).symm
  exact le_antisymm (iSup_le fun _ => iSup_le fun h =>
    Finset.sum_le_sum_of_subset (fun Γ hΓ => (hh Γ).mpr (h Γ hΓ)))
    (le_iSup_of_le s (le_iSup_of_le (fun Γ => (hh Γ).mp) le_rfl))

omit d in
lemma _root_.CrossZero.Transition.Tracks.weight {S : Set ℝ} (h : Tracks F L S) (hg : g ∈ S) :
    limitCycleMultiplicity (F g).field (L g) = 1 :=
  (isHyperbolic_iff_limitCycleMultiplicity_eq_one (h.simple _ hg).1.1).mp (h.simple _ hg).2

lemma left_count (hg : g ∈ Icc (-e) i) : N (F g).field H ρ = 2 := by
  classical
  have hj := hg.2.trans_lt d.order
  have h : g ∈ Ico (-e) j := ⟨hg.1,hj⟩
  have he : g ∈ Icc (-e) e := ⟨hg.1,(hj.trans d.fold.2).le⟩
  have hn := ne_of_apply_ne Qmax (d.first _ h).ne
  rw [d.total (abs_le.mpr he) {L g,M g} (by
    intro Γ
    simp [Listed,mem_Ioo,not_lt.mpr hg.2,hj,hj.ne])]
  rw [Finset.sum_pair hn,d.inner.weight he,d.middle.weight h]
  norm_num

lemma centre_count (hg : g ∈ Ioo i j) : N (F g).field H ρ = 3 := by
  classical
  have h : g ∈ Ico (-e) j := ⟨(d.birth.1.trans hg.1).le,hg.2⟩
  have he : g ∈ Icc (-e) e := ⟨h.1,(hg.2.trans d.fold.2).le⟩
  have h₁ := ne_of_apply_ne Qmax (d.first _ h).ne
  have h₂ := ne_of_apply_ne Qmax (d.next _ hg).ne
  have h₃ := ne_of_apply_ne Qmax ((d.first _ h).trans (d.next _ hg)).ne
  rw [d.total (abs_le.mpr he) {L g,M g,U g} (by
    intro Γ
    simp [Listed,hg,hg.2,hg.2.ne])]
  rw [Finset.sum_insert (by simp [h₁,h₃]),Finset.sum_pair h₂,d.inner.weight he,
    d.middle.weight h,d.outer.weight hg]
  norm_num

lemma fold_count : N (F j).field H ρ = 3 := by
  classical
  have he : j ∈ Icc (-e) e := ⟨(d.birth.1.trans d.order).le,d.fold.2.le⟩
  rw [d.total (abs_le.mpr he) {L j,D} (by intro Γ;simp [Listed,mem_Ioo])]
  rw [Finset.sum_pair (ne_of_apply_ne Qmax d.last.ne),d.inner.weight he,d.contact.2.1]
  norm_num

lemma right_count (hg : g ∈ Ioc j e) : N (F g).field H ρ = 1 := by
  classical
  have he : g ∈ Icc (-e) e := ⟨(d.birth.1.trans (d.order.trans hg.1)).le,hg.2⟩
  rw [d.total (abs_le.mpr he) {L g} (by
    intro Γ
    simp [Listed,mem_Ioo,hg.1.not_gt,hg.1.ne']),Finset.sum_singleton,d.inner.weight he]

end Diagram
end CrossZero.Transition
