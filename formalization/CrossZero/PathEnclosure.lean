module

public import CrossZero.PathPlaneLimit

@[expose] public section

/-! Persistence of enclosure in the limit to a homoclinic loop.
A compact connecting path separates the inner orbit from each
hypothetical point in its component outside a common planar bound. -/
noncomputable section
open Filter Set Topology
namespace CrossZero.Transition
variable {p : Params} {Γ Λ : Orbit} {F : ℝ → Params} {L M U : ℝ → Orbit} {D S : Orbit}
    {z : Plane} {i j e ρ ξ h δ B : ℝ}
open Metric Saddle
variable {J : Filter ℝ} {x y : Plane} {K : Orbit}

lemma Homoclinic.disjoint {X : QuadField} (hh : Homoclinic X z S)
    (hg : IsPeriodicOrbit X Γ) : Γ ⊆ Sᶜ := by
  obtain ⟨hs,γ,hd,_,_,_,hi,_,rfl⟩ := hh
  rintro w hw (rfl|⟨t,rfl⟩)
  · exact periodicOrbit_eval_ne_zero hg _ hw hs.2.1
  obtain ⟨η,T,he,hη⟩ := exists_isMinimalPeriodParam hg _ hw
  have he' : ∀ s, γ (s+t) = η s := quadField_ode_unique_univ
    (X := X) (γ₁ := fun s => γ (s+t)) (γ₂ := η) (t₀ := 0)
    (fun s => HasDerivAt.comp_add_const s t (hd (s+t))) hη.2.1 (by rw [zero_add,he])
  have hT := hi ((he' (0+T)).trans ((hη.2.2.1 0).trans (he' 0).symm))
  exact hη.1.ne (by simpa using (add_right_cancel hT).symm)

lemma fill_mono (h : Γ ⊆ Λ) : filling Γ ⊆ filling Λ := by
  rintro w ⟨u,hu,v,hv,hh⟩
  exact ⟨u,h hu,v,h hv,hh⟩

theorem encloses_limit [NeBot J] (hs : IsCompact S) (hd : Γ ⊆ Sᶜ)
    (hu : Converges U J S) (hl : Approaches L J Γ)
    (hi : ∀ᶠ t in J, (L t).Nonempty ∧ IsPeriodicOrbit (F t).field (U t) ∧
      (∀ z ∈ U t, 0 < q z) ∧ L t ⊆ filling (U t)) : Encloses S Γ := by
  obtain ⟨R,hR⟩ := hs.isBounded.subset_ball 0
  have hb := hu.subset hs isOpen_ball hR
  intro x hx
  refine ⟨hd hx,(filling_compact (isCompact_closedBall (0:Plane) R)).isBounded.subset ?_⟩
  intro y hy
  obtain ⟨K,hK,h₁,h₂,h₃,h₄⟩ := compact_bridge hs (hd hx) hy
  obtain ⟨t,⟨_,hp,hq,hf⟩,hg,ha,w,hw,hv⟩ := (hi.and (hb.and
    ((hu.subset hs h₂.isClosed.isOpen_compl h₄).and
      (hl.meet (hi.mono fun _ he => he.1) hx hK)))).exists
  have hn : K ⊆ (U t)ᶜ := fun z hz ht => ha ht hz
  have hsub := subset_filling hp hq h₃ hn ⟨w,hw,hf hv⟩
  exact fill_mono (hg.trans ball_subset_closedBall) (hsub h₁)

end CrossZero.Transition
