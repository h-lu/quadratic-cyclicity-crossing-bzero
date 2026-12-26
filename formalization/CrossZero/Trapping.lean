module

public import CrossZero.Continue

@[expose] public section

/-! Competing periodic trajectories give genuine two-sided trapping
for every intermediate regular turn. -/

noncomputable section
open Set Filter Topology
namespace CrossZero

variable {X : QuadField} {p : Params} {σ T Q : ℝ} {γ : ℝ → Plane} {Γ Γ₁ Γ₂ : Orbit}

lemma Segment.meets (hd : Segment (σ • X) γ T) (h : IsPeriodicOrbit X Γ)
    {t : ℝ} (ht : t ∈ Icc 0 T) (hm : γ t ∈ Γ) : γ 0 ∈ Γ := by
  obtain ⟨u,S,he,hu⟩ := exists_isMinimalPeriodParam h _ hm
  let η := fun r => u (σ*(r-t))
  have hη : Segment (σ • X) η T := by
    intro r _
    rw [QuadField.eval_smul]
    have harg := ((hasDerivAt_id' r).sub_const t).const_mul σ
    rw [mul_one] at harg
    exact (hu.2.1 _).scomp r harg
  have he' : γ t = η t := by simpa [η] using he.symm
  have h0 := quadField_ode_unique (X := σ • X) (γ₁ := γ) (γ₂ := η)
    isPreconnected_Icc ht (fun u hi => (hd u hi).hasDerivWithinAt)
    (fun u hi => (hη u hi).hasDerivWithinAt) he' 0 (left_mem_Icc.mpr (ht.1.trans ht.2))
  rw [h0]
  exact hu.mem _

lemma Segment.filling_iff (hd : Segment (σ • p.field) γ T)
    (hΓ : IsPeriodicOrbit p.field Γ) (hp : ∀ z ∈ Γ, 0 < q z) (hn : γ 0 ∉ Γ)
    {t : ℝ} (ht : t ∈ Icc 0 T) : γ t ∈ filling Γ ↔ γ 0 ∈ filling Γ := by
  have hs := isPreconnected_Icc.image γ hd.continuousOn
  have ha (z) (hz : z ∈ γ '' Icc 0 T) (hf : z ∈ filling Γ) : z ∈ interior (filling Γ) := by
    obtain ⟨u,hu,rfl⟩ := hz
    exact filling_interior hΓ hp hf (fun he => hn (hd.meets hΓ hu he))
  have hsub : γ '' Icc 0 T ⊆ interior (filling Γ) ∪ (filling Γ)ᶜ := by
    intro z hz
    by_cases h : z ∈ filling Γ
    · exact .inl (ha z hz h)
    · exact .inr h
  have aux (s u : ℝ) (h₁ : s ∈ Icc 0 T) (h₂ : u ∈ Icc 0 T) (h : γ s ∈ filling Γ) :
      γ u ∈ filling Γ := by
    have hmem : γ s ∈ γ '' Icc 0 T := mem_image_of_mem _ h₁
    have hi := hs.subset_left_of_subset_union isOpen_interior
      (filling_compact (periodicOrbit_isCompact hΓ)).isClosed.isOpen_compl
      (disjoint_compl_right.mono_left interior_subset) hsub ⟨_,hmem,ha _ hmem h⟩
    exact interior_subset (hi (mem_image_of_mem _ h₂))
  have h₀ := left_mem_Icc.mpr (ht.1.trans ht.2)
  exact ⟨aux _ _ ht h₀,aux _ _ h₀ ht⟩

lemma compact_annulus (h₂ : IsPeriodicOrbit p.field Γ₂) (Γ₁ : Orbit) :
    IsCompact (annulus Γ₁ Γ₂) :=
  (filling_compact (periodicOrbit_isCompact h₂)).inter_right isOpen_interior.isClosed_compl

namespace Params

theorem between_trapped (hg : StrictAntiOn p.revG (Icc 0 (1/4)))
    (h₁ : IsPeriodicOrbit p.field Γ₁) (h₂ : IsPeriodicOrbit p.field Γ₂)
    (hh : 256 < Qmax Γ₁) (hQ : Q ∈ Ioo (Qmax Γ₁) (Qmax Γ₂))
    (hl : ∃ z ∈ Γ₂, q z < 1/4) (σ : ℝ) :
    ∃ γ : ℝ → Plane, γ 0 = upperTurn p.δ Q ∧
      (∀ t ≥ 0, HasDerivAt γ ((σ • p.field).eval (γ t)) t) ∧
      ∀ t ≥ 0, γ t ∈ annulus Γ₁ Γ₂ := by
  have hq : 4 ≤ Q := by linarith [hQ.1]
  have ho : 0 < Qmax Γ₂ := by linarith [hQ.2]
  have hp₁ := h₁.q_pos_of_high (h₁.above_iff.mpr (by linarith))
  have hp₂ := h₂.q_pos_of_high (h₂.above_iff.mpr ho)
  obtain ⟨w,hw,hw'⟩ := hl
  have hin := turn_mem_filling h₂ hp₂ hw (show q w ≤ Q by linarith) hQ.2.le
  have hout : upperTurn p.δ Q ∉ filling Γ₁ := by
    intro h
    have ht := height_le_max h₁ h
    rw [q_upperTurn] at ht
    exact hQ.1.not_ge ht
  have hn₁ : upperTurn p.δ Q ∉ Γ₁ := fun he => hout (mem_filling he)
  have hr : p.regular Q := ⟨by linarith,high_negative hg hq hQ.2.le (h₂.regular_max ho).2⟩
  have hn₂ : upperTurn p.δ Q ∉ Γ₂ := fun he => hQ.2.ne' (h₂.max_of_regular hr he)
  apply forward_complete (compact_annulus h₂ Γ₁)
    (show upperTurn p.δ Q ∈ annulus Γ₁ Γ₂ from ⟨hin,fun he => hout (interior_subset he)⟩)
  intro γ T hd hz t ht
  rw [← hz] at hn₁ hn₂ hin hout
  exact ⟨(hd.filling_iff h₂ hp₂ hn₂ ht).mpr hin,
    fun h => hout ((hd.filling_iff h₁ hp₁ hn₁ ht).mp (interior_subset h))⟩

theorem trapped :
    ∀ᶠ p : Params in 𝓝 0, ∀ Γ₁ Γ₂ : Orbit, IsPeriodicOrbit p.field Γ₁ →
      IsPeriodicOrbit p.field Γ₂ → 256 < Qmax Γ₁ → ∀ Q ∈ Ioo (Qmax Γ₁) (Qmax Γ₂),
      ∀ σ : ℝ, ∃ γ : ℝ → Plane, γ 0 = upperTurn p.δ Q ∧
        (∀ t ≥ 0, HasDerivAt γ ((σ • p.field).eval (γ t)) t) ∧
        ∀ t ≥ 0, γ t ∈ annulus Γ₁ Γ₂ := by
  filter_upwards [eventually_revG,escape (show (1:ℝ) ≤ 4 by norm_num)]
    with p hg he Γ₁ Γ₂ h₁ h₂ hh Q hQ
  have hhi : Above Γ₂ (16*(4:ℝ)^2) := h₂.above_iff.mpr (by norm_num; linarith [hQ.1,hQ.2])
  exact between_trapped hg h₁ h₂ hh hQ (he _ h₂ hhi).2.1

end Params
end CrossZero
