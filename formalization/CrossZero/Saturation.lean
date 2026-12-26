module

public import CrossZero.ZeroSharp

@[expose] public section

/-! If a finite family exhausts a geometric upper bound in a tube,
the family lists all its limit cycles and the weighted count is exact. -/
noncomputable section
open Set Filter Topology Metric
namespace CrossZero

variable {X : QuadField} {G : Graphic} {m : ℕ} {ρ : ℝ}

theorem exhaust_of_encard {ι α : Type} [Fintype ι] {g : ι → α}
    (hi : Function.Injective g) {s : Set α} (hs : ∀ i, g i ∈ s)
    (hm : s.encard ≤ Fintype.card ι) :
    ∀ x ∈ s, ∃ i, g i = x := by
  classical
  have hu : (↑(Finset.univ.image g) : Set α) ⊆ s := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact hs i
  have he := (Finset.univ.image g).finite_toSet.eq_of_subset_of_encard_le hu (by
    rw [encard_coe_eq_coe_finsetCard,Finset.card_image_of_injective _ hi,Finset.card_univ]
    exact hm)
  intro x hx
  rw [← he] at hx
  obtain ⟨i,_,h⟩ := Finset.mem_image.mp hx
  exact ⟨i,h⟩

theorem Realizes.exact_count (h : Realizes X G m ρ)
    (hne : G.Nonempty) (hc : IsCompact G)
    (hge : geometricCount X (InTube G ρ) ≤ m) :
    N X G ρ = m ∧ ∀ Γ, IsLimitCycle X Γ → InTube G ρ Γ →
      IsHyperbolic X Γ ∧ cycleHausdorffDist Γ G < ρ := by
  have hl := h.le_count hne hc
  obtain ⟨γ,hi,hγ⟩ := h
  have hu := exhaust_of_encard hi (s := {Γ | IsLimitCycle X Γ ∧ InTube G ρ Γ})
    (by
      intro i
      have hp := (hγ i).1.1
      exact ⟨(hγ i).1,inTube_of_hausdorffDist_lt hne hc (hp.nonempty.image _)
        ((periodicOrbit_isCompact hp).image continuous_poincareEmbed) (hγ i).2.2⟩)
    (by rw [Fintype.card_fin]; exact hge)
  have hh : ∀ Γ, IsLimitCycle X Γ → InTube G ρ Γ →
      IsHyperbolic X Γ ∧ cycleHausdorffDist Γ G < ρ := by
    intro Γ hΓ ht
    obtain ⟨i,rfl⟩ := hu Γ ⟨hΓ,ht⟩
    exact (hγ i).2
  exact ⟨le_antisymm ((N_le_geometricCount fun Γ hΓ ht => (hh Γ hΓ ht).1).trans hge) hl,hh⟩

theorem zero_saturated_sequence :
    ∃ ρ > 0, ∃ X : ℕ → QuadField, (∀ j, (X j).p20 = 0) ∧
      Tendsto X atTop (𝓝 (X_B 0)) ∧
      (∀ ε > 0, ∀ᶠ j in atTop, Realizes (X j) H 3 ε) ∧
      ∀ᶠ j in atTop, N (X j) H ρ = 3 ∧
        ∀ Γ, IsLimitCycle (X j) Γ → InTube H ρ Γ → IsHyperbolic (X j) Γ := by
  obtain ⟨ρ,hρ,η,hη,hg⟩ := uniform_geometric
  obtain ⟨X,hB,hX,he⟩ := zero_sharp_sequence
  refine ⟨ρ,hρ,X,hB,hX,he,?_⟩
  filter_upwards [hX.eventually (ball_mem_nhds _ hη),he ρ hρ] with j hj hr
  have h := hr.exact_count nonempty_hemicycle isCompact_hemicycle (by
    norm_num
    exact hg _ (by rwa [dist_eq_norm] at hj))
  exact ⟨h.1,fun Γ hΓ ht => (h.2 Γ hΓ ht).1⟩

end CrossZero
