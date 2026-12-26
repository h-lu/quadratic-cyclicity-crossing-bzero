module

public import CrossZero.TheoremThree

@[expose] public section

/-! The strict ordering of the maxima puts each entire smaller cycle
in a bounded component of the complement of the larger cycle.
All complements here are taken in the original plane. -/
noncomputable section
open Filter Set Topology
namespace CrossZero.Transition
variable {p : Params} {Γ Λ : Orbit} {F : ℝ → Params} {L M U : ℝ → Orbit} {D S : Orbit}
    {z : Plane} {i j e ρ ξ h δ B : ℝ}

def Encloses (Λ Γ : Orbit) := ∀ z ∈ Γ, Surrounds Λ z

lemma periodic_connected {X : QuadField} (hp : IsPeriodicOrbit X Γ) : IsPreconnected Γ := by
  obtain ⟨γ,_,_,hd,_,rfl,_⟩ := hp
  exact isPreconnected_range (continuous_iff_continuousAt.mpr fun t =>
    (hd t).continuousAt)

lemma subset_filling {A : Set Plane} (hl : IsPeriodicOrbit p.field Λ)
    (hp : ∀ z ∈ Λ, 0 < q z) (ha : IsPreconnected A) (hn : A ⊆ Λᶜ)
    (hs : (A ∩ filling Λ).Nonempty) : A ⊆ filling Λ := by
  have hc : A ⊆ interior (filling Λ) ∪ (filling Λ)ᶜ := by
    intro z hz
    by_cases h : z ∈ filling Λ
    · exact Or.inl (filling_interior hl hp h (hn hz))
    exact Or.inr h
  obtain ⟨x,hx,hx'⟩ := hs
  exact (ha.subset_left_of_subset_union isOpen_interior
    (filling_compact (periodicOrbit_isCompact hl)).isClosed.isOpen_compl
    (disjoint_compl_right.mono_left interior_subset) hc
    ⟨x,hx,filling_interior hl hp hx' (hn hx)⟩).trans interior_subset

theorem inside_of_height (hr : StrictAntiOn p.revG (Icc 0 (1/4)))
    (hg : IsPeriodicOrbit p.field Γ) (hl : IsPeriodicOrbit p.field Λ)
    (hh : 4 < Qmax Γ) (he : Qmax Γ < Qmax Λ) : Γ ⊆ filling Λ ∧ Encloses Λ Γ := by
  have hp := hl.q_pos_of_high (hl.above_iff.mpr (by linarith))
  obtain ⟨u,hu,hm⟩ := (periodicOrbit_isCompact hl).exists_isMinOn hl.nonempty
    continuous_q.continuousOn
  have hx := turn_mem_filling hl hp hu ((Params.low_min hr hl hp hu hm).trans hh).le he.le
  have hn (z : Plane) (hz : z ∈ Γ) : z ∉ Λ :=
    fun hw => he.ne (congrArg Qmax (orbit_eq_of_mem hg hl hz hw))
  have hi := subset_filling hl hp (periodic_connected hg) (fun _ => hn _)
    ⟨_,hg.upper_mem rfl,hx⟩
  exact ⟨hi,fun z hz => surrounds_of_filling hl hp (hi hz) (hn _ hz)⟩

def Positioned (p : Params) :=
  small p.B p.k p.α p.b p.δ ∧ StrictAntiOn p.revG (Icc 0 (1/4))

lemma positioned_near : ∀ᶠ p in 𝓝 (0:Params), Positioned p :=
  Params.eventually_small.and Params.eventually_revG

lemma Positioned.high (r : Positioned p) (hg : IsPeriodicOrbit p.field Γ)
    (hi : cycleHausdorffDist Γ H < captureRadius 64) : 4 < Qmax Γ := by
  have ht := inTube_of_hausdorffDist_lt nonempty_hemicycle isCompact_hemicycle
    (hg.nonempty.image _) ((periodicOrbit_isCompact hg).image continuous_poincareEmbed) hi
  obtain ⟨_,Q,hQ,hz,_⟩ := capture (by norm_num : (0:ℝ) ≤ 64) r.1 hg ht
  have hq : 64 < Qmax Γ := hg.above_iff.mp ⟨_,hz,by rwa [q_upperTurn]⟩
  linarith

end CrossZero.Transition
