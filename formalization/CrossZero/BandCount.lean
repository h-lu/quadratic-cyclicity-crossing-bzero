module

public import CrossZero.BandDirection
public import CrossZero.OrientedZeros

@[expose] public section

/-! A uniform bound with actual return multiplicities for the
part of the original tube inside a compact interior band. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.UpperArc
variable {ε : ℝ}

theorem band_mass (C : ℝ) (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ M : ℝ, 256 ≤ M ∧ ∀ᶠ p in 𝓝 (0:Params), ∀ s : Finset ℝ,
      (∀ Q ∈ s, M < Q ∧ Band C ε p Q ∧ p.root Q ∧ IsolatedZero p.f Q) →
      ∑ Q ∈ s, zeroOrder p.f Q ≤ 2 := by
  obtain ⟨M,hM,ho⟩ := band_orientation C he he'
  refine ⟨M,hM,?_⟩
  filter_upwards [ho,Params.high_counted_rolle] with p hp hr s hs
  rcases s.eq_empty_or_nonempty with h|h
  · simp [h]
  obtain ⟨a,ha,b,hb,_,_,ht,u,hu,hc⟩ :=
    hr 1 one_ne_zero s h fun x hx => ⟨hM.trans_lt (hs _ hx).1,(hs _ hx).2.2.1⟩
  obtain ⟨_,hv,hx,hi⟩ := hs _ hb
  have hcont : ContinuousOn (p.D 1) (Icc a b) :=
    fun Q hQ => ((ht Q hQ).D_smooth 1).here.continuousAt.continuousWithinAt
  have hh := oriented_count hcont (β := p.signedPhase)
    (fun t hq => hp _ hv hx hi _ ((hs _ ha).1.trans_le hq.1) hq.2 (ht t hq).passes) u hu
  exact hc.trans ((add_le_add_left hh _).trans (by norm_num))

theorem band_tube (C : ℝ) (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ ρ > 0, ∀ᶠ p in 𝓝 (0:Params),
      cycleMultiplicityIn p.field (fun Γ => InTube H ρ Γ ∧ Band C ε p (Qmax Γ)) ≤ 2 := by
  classical
  obtain ⟨M,hM,h⟩ := band_mass C he he'
  have hM' : 0 ≤ M := by linarith
  refine ⟨captureRadius M,captureRadius_pos hM',?_⟩
  filter_upwards [h,Params.eventually_small,Params.high_multiplicity] with p hc hs hm
  unfold cycleMultiplicityIn
  refine iSup_le fun s => iSup_le fun ht => ?_
  have hp (Γ) (hΓ : Γ ∈ s) : M < Qmax Γ := by
    obtain ⟨_,Q,hQ,hz,_⟩ := capture hM' hs (ht Γ hΓ).1.1 (ht Γ hΓ).2.1
    exact (ht Γ hΓ).1.1.above_iff.mp ⟨_,hz,by rwa [q_upperTurn]⟩
  have he (Γ) (hΓ : Γ ∈ s) := hm Γ (ht Γ hΓ).1.1 (by linarith [hp Γ hΓ])
  have hi : InjOn Qmax (↑s : Set Orbit) :=
    fun Γ hΓ Γ' hΓ' e => (ht Γ hΓ).1.1.eq_of_max (ht Γ' hΓ').1.1 e
  have hu := hc (s.image Qmax) (by
    intro Q hQ
    obtain ⟨Γ,hΓ,rfl⟩ := Finset.mem_image.mp hQ
    exact ⟨hp _ hΓ,(ht _ hΓ).2.2,(he _ hΓ).1,(he _ hΓ).2.2.2.1.mp (ht _ hΓ).1⟩)
  rw [Finset.sum_image hi] at hu
  exact le_trans (le_of_eq (Finset.sum_congr rfl fun Γ hΓ => (he _ hΓ).2.2.1)) hu

end CrossZero.UpperArc
