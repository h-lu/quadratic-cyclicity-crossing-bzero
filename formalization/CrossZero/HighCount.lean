module

public import CrossZero.Multiplicity

@[expose] public section

/-! Reduction of the tube total to the finite sums in (9.1a).
All sums are in ℕ∞, with no finiteness assumption on the full locus. -/

noncomputable section
open Set Filter Topology
namespace CrossZero

lemma N_mono {X : QuadField} {G G' : Graphic} {ρ ρ' : ℝ}
    (h : ∀ Γ : Orbit, IsLimitCycle X Γ → InTube G ρ Γ → InTube G' ρ' Γ) :
    N X G ρ ≤ N X G' ρ' := by
  unfold N cycleMultiplicityIn
  refine iSup_le fun s => iSup_le fun hs => le_iSup_of_le s (le_iSup_of_le ?_ le_rfl)
  exact fun Γ hΓ => ⟨(hs _ hΓ).1,h _ (hs _ hΓ).1 (hs _ hΓ).2⟩

lemma N_mono_radius {X : QuadField} {G : Graphic} {ρ ρ' : ℝ} (h : ρ ≤ ρ') :
    N X G ρ ≤ N X G ρ' :=
  N_mono fun _ _ hΓ _ hu => lt_of_lt_of_le (hΓ hu) h

namespace Params

def rootOrbit (p : Params) (Q : ℝ) : Orbit := by
  classical
  exact if h : ∃ Γ : Orbit, IsPeriodicOrbit p.field Γ ∧ Qmax Γ = Q then h.choose else ∅

theorem root.orbit {p : Params} {Q : ℝ} (h : p.root Q) (hq : 1/2 ≤ Q) :
    IsPeriodicOrbit p.field (p.rootOrbit Q) ∧ Qmax (p.rootOrbit Q) = Q := by
  have he := (h.periodic hq).exists
  unfold rootOrbit
  rw [dite_eq_left he]
  exact he.choose_spec

def isolatedMass (p : Params) (M : ℝ) : ℕ∞ :=
  ⨆ (s : Finset ℝ) (_ : ∀ u ∈ s, M < u ∧ p.root u ∧ IsolatedZero p.f u),
    ∑ u ∈ s, zeroOrder p.f u

theorem isolatedMass_le_iff {p : Params} {M : ℝ} {m : ℕ∞} :
    p.isolatedMass M ≤ m ↔ ∀ s : Finset ℝ,
      (∀ u ∈ s, M < u ∧ p.root u ∧ IsolatedZero p.f u) → ∑ u ∈ s, zeroOrder p.f u ≤ m := by
  simp only [isolatedMass,iSup_le_iff]

/-- The two counts above the *same* height cutoff agree, including for
infinite sets and for infinite-order isolated zeros. -/
theorem count_eq :
    ∀ᶠ p : Params in 𝓝 0, ∀ M : ℝ, 64 ≤ M →
      cycleMultiplicityIn p.field (fun Γ => M < Qmax Γ) = p.isolatedMass M := by
  classical
  filter_upwards [high_multiplicity] with p hm M hM
  apply le_antisymm
  · unfold cycleMultiplicityIn isolatedMass
    refine iSup_le fun s => iSup_le fun hs => le_iSup_of_le (s.image Qmax) ?_
    have hp (Γ) (h : Γ ∈ s) := hm Γ (hs _ h).1.1 (hM.trans_lt (hs _ h).2)
    have hi : InjOn Qmax (↑s : Set Orbit) :=
      fun Γ hΓ Γ' hΓ' e => (hs Γ hΓ).1.1.eq_of_max (hs Γ' hΓ').1.1 e
    have hr : ∀ u ∈ s.image Qmax, M < u ∧ p.root u ∧ IsolatedZero p.f u := by
      intro u hu
      obtain ⟨Γ,hΓ,rfl⟩ := Finset.mem_image.mp hu
      exact ⟨(hs _ hΓ).2,(hp _ hΓ).1,(hp _ hΓ).2.2.2.1.mp (hs _ hΓ).1⟩
    refine le_iSup_of_le hr ?_
    rw [Finset.sum_image hi]
    exact le_of_eq (Finset.sum_congr rfl fun Γ hΓ => (hp _ hΓ).2.2.1)
  · unfold cycleMultiplicityIn isolatedMass
    refine iSup_le fun s => iSup_le fun hs => le_iSup_of_le (s.image p.rootOrbit) ?_
    have hp (u) (h : u ∈ s) := (hs _ h).2.1.orbit
      (show 1/2 ≤ u by linarith [(hs u h).1])
    have hi : InjOn p.rootOrbit (↑s : Set ℝ) := fun u hu v hv e =>
      (hp u hu).2.symm.trans ((congrArg Qmax e).trans (hp v hv).2)
    have hq (u) (hu : u ∈ s) : M < Qmax (p.rootOrbit u) := by
      rw [(hp _ hu).2]; exact (hs u hu).1
    have hr : ∀ Γ ∈ s.image p.rootOrbit, IsLimitCycle p.field Γ ∧ M < Qmax Γ := by
      intro Γ hΓ
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hΓ
      have h := hm _ (hp u hu).1 (hM.trans_lt (hq u hu))
      refine ⟨h.2.2.2.1.mpr ?_,hq u hu⟩
      rw [(hp u hu).2]
      exact (hs u hu).2.2
    refine le_iSup_of_le hr ?_
    rw [Finset.sum_image hi]
    refine le_of_eq (Finset.sum_congr rfl fun u hu => ?_)
    rw [(hm _ (hp u hu).1 (hM.trans_lt (hq u hu))).2.2.1,(hp u hu).2]

theorem tube_le_high {M : ℝ} (hM : 64 ≤ M) :
    ∀ᶠ p : Params in 𝓝 0, N p.field H (captureRadius M) ≤ p.isolatedMass M := by
  filter_upwards [count_eq,eventually_small] with p he hs
  rw [← he M hM]
  unfold N cycleMultiplicityIn
  refine iSup_le fun s => iSup_le fun h => le_iSup_of_le s (le_iSup_of_le ?_ le_rfl)
  intro Γ hΓ
  obtain ⟨hc,ht⟩ := h Γ hΓ
  obtain ⟨_,Q,hQ,hz,_⟩ := capture (show 0 ≤ M by linarith) hs hc.1 ht
  exact ⟨hc,hc.1.above_iff.mp ⟨_,hz,by rwa [q_upperTurn]⟩⟩

theorem high_le_tube {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ M ≥ (64:ℝ), ∀ᶠ p : Params in 𝓝 0, p.isolatedMass M ≤ N p.field H ρ := by
  obtain ⟨m,_,ht⟩ := high_in_tube hρ
  refine ⟨max 64 m,le_max_left _ _,?_⟩
  filter_upwards [count_eq,ht] with p he hh
  rw [← he _ (le_max_left _ _)]
  unfold N cycleMultiplicityIn
  refine iSup_le fun s => iSup_le fun h => le_iSup_of_le s (le_iSup_of_le ?_ le_rfl)
  exact fun Γ hΓ => ⟨(h Γ hΓ).1,hh _ (h Γ hΓ).1.1
    ((h Γ hΓ).1.1.above_iff.mpr ((le_max_right _ _).trans_lt (h Γ hΓ).2))⟩

end Params
end CrossZero
