module

public import CrossZero.RealizingOrbits

@[expose] public section

/-! Compute N directly with the actual first-return maps. One may
choose a different transverse line on each distinct periodic image.
The formula is valid also for an unbounded supremum of finite sums. -/
noncomputable section
open Filter Set Topology Metric
namespace CrossZero
variable {X : QuadField} {Γ : Orbit} {G : Graphic} {m : ℕ} {ρ ε : ℝ} {γ : Fin m → Orbit}

def RepresentsReturn (X : QuadField) (Γ : Orbit) (P : ℝ → ℝ) :=
  ∃ z n T τ a, IsFirstReturnMap X Γ z n T P τ a

theorem N_by_returns (X : QuadField) (G : Graphic) (ρ : ℝ) :
    N X G ρ =
      ⨆ (s : Finset Orbit) (P : Orbit → ℝ → ℝ)
        (_ : ∀ Γ ∈ s, IsLimitCycle X Γ ∧ InTube G ρ Γ ∧ RepresentsReturn X Γ (P Γ)),
        ∑ Γ ∈ s, returnMultiplicity (P Γ) := by
  classical
  have eqn (s : Finset Orbit) (P : Orbit → ℝ → ℝ)
      (h : ∀ Γ ∈ s, IsLimitCycle X Γ ∧ InTube G ρ Γ ∧ RepresentsReturn X Γ (P Γ)) :
      ∑ Γ ∈ s, returnMultiplicity (P Γ) = ∑ Γ ∈ s, limitCycleMultiplicity X Γ := by
    apply Finset.sum_congr rfl
    intro Γ hΓ
    obtain ⟨z,n,T,τ,a,hr⟩ := (h Γ hΓ).2.2
    exact (limitCycleMultiplicity_eq_returnMultiplicity hr).symm
  unfold N cycleMultiplicityIn
  apply le_antisymm
  · refine iSup_le fun s => iSup_le fun hs => ?_
    let P := fun Γ => Classical.epsilon (RepresentsReturn X Γ)
    have hp : ∀ Γ ∈ s, IsLimitCycle X Γ ∧ InTube G ρ Γ ∧ RepresentsReturn X Γ (P Γ) := by
      intro Γ hΓ
      obtain ⟨hg,hi⟩ := hs Γ hΓ
      obtain ⟨z,hz⟩ := hg.1.nonempty
      obtain ⟨n,T,f,τ,a,hf⟩ := exists_isFirstReturnMap_of_periodicOrbit hg.1 hz
      have hh : ∃ f, RepresentsReturn X Γ f := ⟨f,z,n,T,τ,a,hf⟩
      exact ⟨hg,hi,Classical.epsilon_spec hh⟩
    exact le_iSup_of_le s (le_iSup_of_le P (le_iSup_of_le hp (eqn s P hp).ge))
  refine iSup_le fun s => iSup_le fun P => iSup_le fun h => ?_
  exact le_iSup_of_le s (le_iSup_of_le
    (fun Γ hΓ => ⟨(h Γ hΓ).1,(h Γ hΓ).2.1⟩) (eqn s P h).le)

lemma full_weight (hu : N X G ρ ≤ m) (hi : Function.Injective γ)
    (hh : ∀ i, IsLimitCycle X (γ i) ∧ InTube G ρ (γ i)) :
    CompleteList X G ρ m γ := by
  classical
  have hs : ∀ Γ ∈ Finset.univ.image γ, IsLimitCycle X Γ ∧ InTube G ρ Γ := by
    intro Γ hΓ
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hΓ
    exact hh i
  have hsum : ∑ Γ ∈ Finset.univ.image γ, limitCycleMultiplicity X Γ ≤ (m:ℕ∞) :=
    (le_iSup_of_le _ (le_iSup_of_le hs le_rfl) : _ ≤ N X G ρ).trans hu
  rw [Finset.sum_image hi.injOn] at hsum
  have hw (i : Fin m) := one_le_limitCycleMultiplicity (hh i).1.1
  refine full_list hu hi fun i => ⟨(hh i).1,
    (isHyperbolic_iff_limitCycleMultiplicity_eq_one (hh i).1.1).mpr ?_,(hh i).2⟩
  refine le_antisymm ?_ (hw i)
  let s := Finset.univ.erase i
  have hi' : i ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ _
  have hcard : (1:ℕ∞) + s.card = m := by
    have he := Finset.add_sum_erase Finset.univ (fun _ : Fin m => (1:ℕ∞)) hi'
    simpa [s] using he
  have he := Finset.add_sum_erase Finset.univ (fun j => limitCycleMultiplicity X (γ j)) hi'
  have hge : (s.card : ℕ∞) ≤ ∑ j ∈ s, limitCycleMultiplicity X (γ j) := by
    simpa using Finset.sum_le_sum (s := s) (fun j _ => hw j)
  apply (ENat.add_le_add_iff_right (ENat.natCast_ne_top s.card)).mp
  rw [hcard]
  exact (add_le_add_right hge _).trans (he.trans_le hsum)

end CrossZero
