module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import CrossZero.Hausdorff

@[expose] public section

/-! A horizontal filling of an orbit, used for the topological
meaning of enclosure in §2.3. -/

noncomputable section
open Filter Set Topology
namespace CrossZero

variable {p : Params} {Γ : Orbit} {z u w : Plane}

/-- The point is in a bounded component of the complement. -/
def Surrounds (Γ : Orbit) (z : Plane) : Prop :=
  z ∉ Γ ∧ Bornology.IsBounded (connectedComponentIn Γᶜ z)

/-- Horizontal segments between points of the orbit. -/
def filling (Γ : Orbit) : Orbit :=
  {z | ∃ u ∈ Γ, ∃ w ∈ Γ, q u = q z ∧ q w = q z ∧ u.1 ≤ z.1 ∧ z.1 ≤ w.1}

lemma filling_compact (hc : IsCompact Γ) : IsCompact (filling Γ) := by
  let S : Set ((Plane × Plane) × ℝ) :=
    ((Γ ×ˢ Γ) ×ˢ Icc (0:ℝ) 1) ∩ {a | q a.1.1 = q a.1.2 ∧ a.1.1.1 ≤ a.1.2.1}
  let f : (Plane × Plane) × ℝ → Plane :=
    fun a => (a.1.1.1 + a.2 * (a.1.2.1 - a.1.1.1), a.1.1.2)
  have hs : IsCompact S := by
    apply ((hc.prod hc).prod isCompact_Icc).inter_right
    have he : IsClosed {a : (Plane × Plane) × ℝ | q a.1.1 = q a.1.2} :=
      isClosed_eq (by fun_prop) (by fun_prop)
    exact he.inter (isClosed_le (f := fun a : (Plane × Plane) × ℝ => a.1.1.1)
      (g := fun a => a.1.2.1) (by fun_prop) (by fun_prop))
  suffices f '' S = filling Γ by
    rw [← this]
    exact hs.image (by unfold f; fun_prop)
  ext z
  constructor
  · rintro ⟨⟨⟨u,w⟩,t⟩,⟨⟨⟨hu,hw⟩,ht⟩,he,hle⟩,rfl⟩
    change u.1 ≤ w.1 at hle
    refine ⟨u,hu,w,hw,rfl,he.symm,?_,?_⟩
    · change u.1 ≤ u.1 + t * (w.1-u.1)
      exact le_add_of_nonneg_right (mul_nonneg ht.1 (sub_nonneg.mpr hle))
    · change u.1 + t * (w.1-u.1) ≤ w.1
      have ht' : t ≤ 1 := ht.2
      nlinarith
  · rintro ⟨u,hu,w,hw,eu,ew,hl,hr⟩
    obtain ⟨t,ht,he⟩ : ∃ t ∈ Icc (0:ℝ) 1, u.1 + t * (w.1-u.1) = z.1 := by
      rcases (hl.trans hr).eq_or_lt with e|e
      · exact ⟨0,left_mem_Icc.mpr zero_le_one,by linarith⟩
      · have hp := sub_pos.mpr e
        refine ⟨(z.1-u.1)/(w.1-u.1),
          ⟨div_nonneg (sub_nonneg.mpr hl) hp.le,(div_le_iff₀ hp).mpr (by linarith)⟩,?_⟩
        rw [div_mul_cancel₀ _ hp.ne']
        ring
    exact ⟨((u,w),t),⟨⟨⟨hu,hw⟩,ht⟩,eu.trans ew.symm,hl.trans hr⟩,
      Prod.ext he (add_left_cancel eu)⟩

lemma turn_extreme (hΓ : IsPeriodicOrbit p.field Γ) (hp : ∀ z ∈ Γ, 0 < q z)
    (hu : u ∈ Γ) (hv : speed p.δ u = 0) : IsMaxOn q Γ u ∨ IsMinOn q Γ u := by
  obtain ⟨γ,T,m,h⟩ := exists_upperStart hΓ hp
  obtain ⟨t,ht,rfl⟩ := h.1.cover hu
  rcases ht.1.eq_or_lt with he|ht'
  · rw [← he]
    exact Or.inl h.extrema.2
  rcases lt_trichotomy t m with hl|he|hr
  · exact ((h.2.2.1 _ ⟨ht',hl⟩).ne hv).elim
  · rw [he]
    exact Or.inr h.extrema.1
  · exact ((h.2.2.2.1 _ ⟨hr,ht.2⟩).ne' hv).elim

lemma nonzero_speed_of_chord (hΓ : IsPeriodicOrbit p.field Γ) (hp : ∀ z ∈ Γ, 0 < q z)
    (hu : u ∈ Γ) (hw : w ∈ Γ) (he : q u = q w) (hne : u ≠ w) : speed p.δ u ≠ 0 := by
  intro hv
  have h' : IsMaxOn q Γ w ∨ IsMinOn q Γ w := by
    rcases turn_extreme hΓ hp hu hv with hm|hm
    · exact Or.inl fun _ h => (hm h).trans_eq he
    · exact Or.inr fun _ h => he.symm.trans_le (hm h)
  exact hne (eq_of_q_speed (hp _ hu).ne' he (hv.trans (q_turn_eq hΓ hw h').symm))

/-- A transverse point on the actual orbit can be continued in q
inside any specified neighborhood. -/
lemma open_level (hΓ : IsPeriodicOrbit p.field Γ) (hu : u ∈ Γ) (hv : speed p.δ u ≠ 0)
    {P : Plane → Prop} (hP : ∀ᶠ a in 𝓝 u, P a) :
    ∀ᶠ h in 𝓝 (q u), ∃ a ∈ Γ, q a = h ∧ P a := by
  obtain ⟨γ,T,he,hγ⟩ := exists_isMinimalPeriodParam hΓ u hu
  subst u
  have hd : HasStrictDerivAt (fun t => q (γ t)) (speed p.δ (γ 0)) 0 :=
    hasStrictDerivAt_of_hasDerivAt_of_continuousAt
      (f' := fun t => speed p.δ (γ t)) (.of_forall fun t => deriv_q (hγ.2.1 t))
      ((continuous_speed _).comp hγ.continuous).continuousAt
  rw [← hd.map_nhds_eq hv,eventually_map]
  filter_upwards [hγ.continuous.continuousAt.eventually hP] with t ht
  exact ⟨_,hγ.mem t,rfl,ht⟩

theorem filling_interior (hΓ : IsPeriodicOrbit p.field Γ) (hp : ∀ z ∈ Γ, 0 < q z)
    (hz : z ∈ filling Γ) (hne : z ∉ Γ) : z ∈ interior (filling Γ) := by
  obtain ⟨u,hu,w,hw,eu,ew,hl,hr⟩ := hz
  have hl' := hl.lt_of_ne fun e => hne (Prod.ext e (add_left_cancel eu) ▸ hu)
  have hr' := hr.lt_of_ne fun e => hne (Prod.ext e.symm (add_left_cancel ew) ▸ hw)
  have hne' : u ≠ w := fun e => (hl'.trans hr').ne (congrArg Prod.fst e)
  obtain ⟨a,hua,haz⟩ := exists_between hl'
  obtain ⟨b,hzb,hbw⟩ := exists_between hr'
  have h₁ := open_level hΓ hu (nonzero_speed_of_chord hΓ hp hu hw (eu.trans ew.symm) hne')
    (continuous_fst.continuousAt.eventually (gt_mem_nhds hua))
  have h₂ := open_level hΓ hw (nonzero_speed_of_chord hΓ hp hw hu (ew.trans eu.symm) hne'.symm)
    (continuous_fst.continuousAt.eventually (lt_mem_nhds hbw))
  rw [eu] at h₁
  rw [ew] at h₂
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [continuous_q.continuousAt.eventually h₁,continuous_q.continuousAt.eventually h₂,
    continuous_fst.continuousAt.eventually (Ioo_mem_nhds haz hzb)] with v hv hv' hs
  obtain ⟨x,hx,hex,hxa⟩ := hv
  obtain ⟨y,hy,hey,hby⟩ := hv'
  exact ⟨x,hx,y,hy,hex,hey,(lt_trans hxa hs.1).le,(lt_trans hs.2 hby).le⟩

theorem surrounds_of_filling (hΓ : IsPeriodicOrbit p.field Γ) (hp : ∀ z ∈ Γ, 0 < q z)
    (hz : z ∈ filling Γ) (hne : z ∉ Γ) : Surrounds Γ z := by
  have hc := filling_compact (periodicOrbit_isCompact hΓ)
  have hsub : connectedComponentIn Γᶜ z ⊆ interior (filling Γ) ∪ (filling Γ)ᶜ := by
    intro x hx
    by_cases h : x ∈ filling Γ
    · exact .inl (filling_interior hΓ hp h (connectedComponentIn_subset _ _ hx))
    · exact .inr h
  have hi := isPreconnected_connectedComponentIn.subset_left_of_subset_union
    isOpen_interior hc.isClosed.isOpen_compl (disjoint_compl_right.mono_left interior_subset)
    hsub ⟨z,mem_connectedComponentIn hne,filling_interior hΓ hp hz hne⟩
  exact ⟨hne,hc.isBounded.subset (hi.trans interior_subset)⟩

end CrossZero
