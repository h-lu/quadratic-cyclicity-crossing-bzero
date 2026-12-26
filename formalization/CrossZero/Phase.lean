module

public import CrossZero.LVPositive

@[expose] public section

/-! No drift is possible on the vanishing phase-defect locus once an
actual enclosing orbit exists. This proof does not assume a tail estimate. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.Params

lemma horizontal_direction (p : Params) (σ : ℝ) :
    (asField (σ • p.field)).T (1,0) = 0 := by
  simp [asField,FourCycles.Field.T,FourCycles.Field.quad,FourCycles.Poly.quad,FourCycles.Poly.eval]
  change σ * (0:ℝ) = 0
  ring

theorem phase_drift :
    ∀ᶠ p : Params in 𝓝 0, p.phaseDefect = 0 → ∀ Γ : Orbit, IsPeriodicOrbit p.field Γ →
      Surrounds Γ p.centralEq → p.δ = 0 := by
  filter_upwards [central_mark,centralEq_spec,LV.eventually_flat,LV.witness,eventually_small]
    with p ha he hf hw hs hp Γ hΓ hsur
  by_cases hα : p.α = 0
  · have hb := (phaseDefect_zero_iff.mp hp).1
    exact drift_eq_zero hΓ (by linarith [(abs_le.mp hs.1).1]) hα (by simp [hb,hα])
  have h := LV.locus_of_phase (by linarith [(abs_le.mp hs.2.1).1]) hp hα
  by_contra hδ
  obtain ⟨σ,hσ,hpos⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 < σ*p.δ := by
    rcases lt_or_gt_of_ne hδ with hl|hr
    · exact ⟨-1,Or.inr rfl,by linarith⟩
    exact ⟨1,Or.inl rfl,by linarith⟩
  have he' : (σ • p.field).eval p.centralEq = 0 := by
    rw [QuadField.eval_smul,he.1,smul_zero]
  refine Dulac.exclude (horizontal_direction p σ) he' hw.1 ?_
    (fun C hC => hw.2 C ((Dulac.orient_iff hσ).mp hC)) ((Dulac.orient_iff hσ).mpr hΓ) hsur
  intro γ t hd hpt
  refine ⟨_,LV.derivative h hf hd,lt_add_of_pos_right _ (mul_pos hpos ?_)⟩
  rcases hpt with ht|⟨C,hC,hS,hmem⟩
  · rw [ht]
    exact LV.low_pos h hf ⟨by linarith [ha.2.1],by linarith [ha.2.2]⟩
  exact LV.residual_positive h hf hδ ha ((Dulac.orient_iff hσ).mp hC) hS _ hmem

theorem high_phase :
    ∀ᶠ p : Params in 𝓝 0, p.phaseDefect = 0 → ∀ Q : ℝ, 64 < Q → p.root Q →
      p.δ = 0 ∧ (p.FL =ᶠ[𝓝 Q] p.FR) ∧ ¬ IsolatedZero p.f Q := by
  filter_upwards [phase_drift,surrounds_centre,high_open,eventually_small]
    with p hd he ho hs hp Q hQ hr
  obtain ⟨hΓ,hm⟩ := hr.orbit (by linarith)
  have hδ := hd hp _ hΓ (he.2 _ hΓ (hΓ.above_iff.mpr (hm.symm ▸ hQ)))
  have hi := center_identity (by linarith [(abs_le.mp hs.2.1).1]) hδ hp (ho Q hQ hr) hr.2.2
  exact ⟨hδ,hi,not_isolated_of_eventually_zero (hi.mono fun _ hu => sub_eq_zero.mpr hu)⟩

theorem phase_count :
    ∀ᶠ p : Params in 𝓝 0, p.phaseDefect = 0 →
      p.isolatedMass 64 = 0 ∧ N p.field H (captureRadius 64) = 0 := by
  filter_upwards [high_phase,tube_le_high (M := 64) le_rfl] with p hc ht hp
  have he : p.isolatedMass 64 ≤ 0 := by
    rw [isolatedMass_le_iff]
    intro s hs
    have he : s = ∅ := Finset.eq_empty_of_forall_notMem fun Q hQ =>
      (hc hp Q (hs Q hQ).1 (hs Q hQ).2.1).2.2 (hs Q hQ).2.2
    simp [he]
  exact ⟨nonpos_iff_eq_zero.mp he,nonpos_iff_eq_zero.mp (ht.trans he)⟩

theorem phase_positive :
    ∀ᶠ p : Params in 𝓝 0, ∀ Q : ℝ, 64 < Q → p.root Q → IsolatedZero p.f Q →
      0 < p.phaseDefect := by
  filter_upwards [high_phase] with p hp Q hQ h hi
  exact lt_of_le_of_ne (by unfold phaseDefect; positivity) fun e => (hp e.symm Q hQ h).2.2 hi

end CrossZero.Params
