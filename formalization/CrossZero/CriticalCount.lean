module

public import CrossZero.ChainLocalization
public import CrossZero.OrientedZeros

@[expose] public section

/-! From the direction of critical zeros to the actual weighted
count on any tube whose maxima lie in the prescribed interval. -/
noncomputable section
open Set Filter Topology Metric
namespace CrossZero

namespace Saddle
open Power.Negative

lemma asym_ne {p : Params} {Q : ℝ} (h : IsolatedZero p.f Q) : asym p ≠ 0 := by
  intro he
  have ha : p.α = 0 := congrArg Prod.fst he
  have hb : p.b = 0 := congrArg (fun x : Axis => x.2.1) he
  have hδ : p.δ = 0 := congrArg (fun x : Axis => x.2.2) he
  have er : rev p = p := by
    rw [rev,ha,hb,hδ,neg_zero]
    exact Prod.ext rfl (Prod.ext rfl (Prod.ext ha.symm (Prod.ext hb.symm hδ.symm)))
  obtain ⟨t,ht,he'⟩ := ((eventually_mem_set.mpr
    (self_mem_nhdsWithin (s := Ioi Q) (a := Q))).and (h.filter_mono nhdsWithin_le_nhds)).exists
  exact (show Q < t from ht).ne' (he'.mp (by rw [Params.f,FR_eq,er,sub_self]))

def Oriented (p : Params) (I : Set ℝ) :=
  ∀ X ∈ I, Closes p X → p.f X = 0 → IsolatedZero p.f X →
    ∀ Q ∈ I, Q ≤ X → p.D 1 Q = 0 → p.b * deriv (p.D 1) Q < 0

theorem oriented_negative {d : ℝ} (hd : Power.Negative.small d) :
    ∃ ε > 0, ∀ᶠ p in 𝓝 (ref d), Oriented p (ball (top d) ε) := by
  obtain ⟨l⟩ := law hd
  let f := fun z : Params × ℝ × ℝ => (z.1,z.2.1)
  have ht : Tendsto f (𝓝 (ref d,top d,top d)) (𝓝 (tip d)) :=
    continuousAt_fst.prodMk_nhds continuousAt_snd.fst
  obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff.mp (l.orientation.and
    (ht.eventually l.admissible_closes))
  refine ⟨ε,hε,Metric.eventually_nhds_iff.mpr ⟨ε,hε,?_⟩⟩
  intro p hp X hX hc hf hi Q hQ hle hz
  have hh := he (y := (p,X,Q)) (by
    rw [Prod.dist_eq,max_lt_iff]
    exact ⟨hp,by rw [Prod.dist_eq]; exact max_lt hX hQ⟩)
  have ha := hh.2 hc
  exact hh.1 (asym_ne hi) hc hf ⟨hle.trans_lt ha.1,hle.trans_lt ha.2⟩ hz

theorem counted_oriented :
    ∀ᶠ p : Params in 𝓝 0, ∀ I : Set ℝ, OrdConnected I → Oriented p I →
    ∀ s : Finset ℝ, (∀ x ∈ s, x ∈ I ∧ 256 < x ∧ p.root x ∧ IsolatedZero p.f x) →
    ∑ x ∈ s, zeroOrder p.f x ≤ 2 := by
  filter_upwards [Params.high_counted_rolle] with p hr I hI ho s hs
  rcases s.eq_empty_or_nonempty with he|hn
  · simp [he]
  obtain ⟨a,ha,b,hb,_,_,ht,u,hu,hc⟩ :=
    hr 1 one_ne_zero s hn fun x hx => ⟨(hs _ hx).2.1,(hs _ hx).2.2.1⟩
  obtain ⟨hm,hb',hroot,hi⟩ := hs _ hb
  have hcl : Closes p b := (hroot.periodic (by linarith)).exists
  have hcont : ContinuousOn (p.D 1) (Icc a b) :=
    fun Q hQ => ((ht Q hQ).D_smooth 1).here.continuousAt.continuousWithinAt
  have hh := oriented_count hcont (β := p.b)
    (fun t ht => ho _ hm hcl hroot.2.2 hi t (hI.out (hs _ ha).1 hm ht) ht.2) u hu
  exact hc.trans ((add_le_add_left hh _).trans (by norm_num))

theorem tube_oriented :
    ∀ᶠ p : Params in 𝓝 0, ∀ I : Set ℝ, OrdConnected I → Oriented p I →
    ∀ G : Graphic, ∀ ρ : ℝ, (∀ Γ : Orbit, IsPeriodicOrbit p.field Γ → InTube G ρ Γ →
      256 < Qmax Γ ∧ Qmax Γ ∈ I) → N p.field G ρ ≤ 2 := by
  classical
  filter_upwards [counted_oriented,Params.high_multiplicity] with p hc hm I hI ho G ρ hh
  unfold N cycleMultiplicityIn
  refine iSup_le fun s => iSup_le fun hs => ?_
  have hp (Γ) (h : Γ ∈ s) := hh Γ (hs Γ h).1.1 (hs Γ h).2
  have he (Γ) (h : Γ ∈ s) := hm Γ (hs Γ h).1.1 (by linarith [(hp Γ h).1])
  have hi : InjOn Qmax (↑s : Set Orbit) :=
    fun Γ hΓ Γ' hΓ' e => (hs Γ hΓ).1.1.eq_of_max (hs Γ' hΓ').1.1 e
  have hu := hc I hI ho (s.image Qmax) (by
    intro x hx
    obtain ⟨Γ,hΓ,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨(hp _ hΓ).2,(hp _ hΓ).1,(he _ hΓ).1,(he _ hΓ).2.2.2.1.mp (hs _ hΓ).1⟩)
  rw [Finset.sum_image hi] at hu
  exact le_trans (le_of_eq (Finset.sum_congr rfl fun Γ hΓ => (he _ hΓ).2.2.1)) hu

end Saddle
end CrossZero
