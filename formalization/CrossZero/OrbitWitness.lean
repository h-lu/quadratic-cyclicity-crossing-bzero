module

public import CrossZero.TheoremTwo

@[expose] public section

/-! A single list at the fixed tube radius exhausts the weighted
bound and witnesses all smaller accuracies once they are attained. -/
noncomputable section
open Filter Set Topology Metric
namespace CrossZero
variable {X : QuadField} {Γ : Orbit} {G : Graphic} {m : ℕ} {ρ ε : ℝ} {γ : Fin m → Orbit}

def ReturnOrder (X : QuadField) (Γ : Orbit) (m : ℕ∞) :=
  (∀ z ∈ Γ, ∀ n, det2 (X.eval z) n ≠ 0 →
    ∃ T P τ a, IsFirstReturnMap X Γ z n T P τ a ∧ returnMultiplicity P = m) ∧
  (∀ z n T P τ a, IsFirstReturnMap X Γ z n T P τ a → returnMultiplicity P = m)

theorem returnOrder (hp : IsPeriodicOrbit X Γ) :
    ReturnOrder X Γ (limitCycleMultiplicity X Γ) := by
  constructor
  · intro z hz n hn
    obtain ⟨c,T,he,hh⟩ := exists_isMinimalPeriodParam hp z hz
    obtain ⟨P,τ,a,hr⟩ := exists_isFirstReturnMap he hh hn
    exact ⟨_,_,_,_,hr,(limitCycleMultiplicity_eq_returnMultiplicity hr).symm⟩
  exact fun _ _ _ _ _ _ hr => (limitCycleMultiplicity_eq_returnMultiplicity hr).symm

structure CompleteList (X : QuadField) (G : Graphic) (ρ : ℝ) (m : ℕ)
    (γ : Fin m → Orbit) : Prop where
  count : N X G ρ = m
  distinct : Function.Injective γ
  cycle : ∀ i, IsLimitCycle X (γ i) ∧ IsHyperbolic X (γ i) ∧ ReturnOrder X (γ i) 1
  all : ∀ Γ, IsLimitCycle X Γ ∧ InTube G ρ Γ ↔ ∃ i, γ i = Γ

lemma full_list (h : N X G ρ ≤ m) (hi : Function.Injective γ)
    (hh : ∀ i, IsLimitCycle X (γ i) ∧ IsHyperbolic X (γ i) ∧ InTube G ρ (γ i)) :
    CompleteList X G ρ m γ := by
  classical
  let s := Finset.univ.image γ
  have hs : ∀ Γ ∈ s, IsLimitCycle X Γ ∧ InTube G ρ Γ := by
    intro Γ hΓ
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hΓ
    exact ⟨(hh i).1,(hh i).2.2⟩
  have hw (i) : limitCycleMultiplicity X (γ i) = 1 :=
    (isHyperbolic_iff_limitCycleMultiplicity_eq_one (hh i).1.1).mp (hh i).2.1
  have he : ∑ Λ ∈ s, limitCycleMultiplicity X Λ = m := by
    rw [Finset.sum_image hi.injOn];simp [hw]
  have hb : ∀ t : Finset Orbit, (∀ Γ ∈ t, IsLimitCycle X Γ ∧ InTube G ρ Γ) →
      ∑ Λ ∈ t, limitCycleMultiplicity X Λ ≤ N X G ρ :=
    fun t ht => le_iSup_of_le t (le_iSup_of_le ht le_rfl)
  refine ⟨le_antisymm h (he.symm.trans_le (hb s hs)),hi,
    fun i => ⟨(hh i).1,(hh i).2.1,hw i ▸ returnOrder (hh i).1.1⟩,?_⟩
  intro Γ
  refine ⟨fun hg => ?_,?_⟩
  · have hm : Γ ∈ s := by
      by_contra hn
      have hu := (hb (insert Γ s) (by
        intro Λ hΛ
        rcases Finset.mem_insert.mp hΛ with rfl|h'
        · exact hg
        exact hs Λ h')).trans h
      rw [Finset.sum_insert hn,he,add_comm] at hu
      have ht := (add_le_add_right (one_le_limitCycleMultiplicity hg.1.1) (m:ℕ∞)).trans hu
      exact ((ENat.lt_add_one_iff (ENat.natCast_ne_top m)).mpr le_rfl).not_ge ht
    obtain ⟨i,_,heq⟩ := Finset.mem_image.mp hm
    exact ⟨i,heq⟩
  rintro ⟨i,rfl⟩
  exact ⟨(hh i).1,(hh i).2.2⟩

end CrossZero
