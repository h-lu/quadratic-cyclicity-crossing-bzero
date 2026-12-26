module

public import CrossZero.Bottom

@[expose] public section

/-! Each ray in the upper half-plane hits the upper arc, uniformly
far out when the maximum height tends to infinity. -/

noncomputable section
open Filter Set Topology
namespace CrossZero.Params

variable {R : ℝ}

/-- A point of the high arc with y nonnegative lies outside the half
radius in the plane. -/
theorem upper_norm (hR : 2 ≤ R) :
    ∀ᶠ p : Params in 𝓝 0, ∀ Γ : Orbit, IsPeriodicOrbit p.field Γ →
      (∃ z ∈ Γ, 16*R^2 < q z) →
      ∀ z ∈ Γ, 1 ≤ q z → (R/2)^2 ≤ z.1^2 + z.2^2 := by
  have hR₁ : 1 ≤ R := by linarith
  have hR' : 1/R ≤ 1 := (div_le_iff₀ (by linarith : 0 < R)).mpr (by linarith)
  filter_upwards [escape hR₁] with p he Γ hΓ hh z hz hq
  rcases le_total (q z) R with ha|ha
  · rcases (he Γ hΓ hh).2.2 z hz ⟨hR'.trans hq,ha⟩ with h|h <;>
      nlinarith [h.2,sq_nonneg z.2]
  · unfold q at ha
    nlinarith [sq_nonneg z.1]

/-- Sweep of the upper directions, including both horizontal endpoints.
The bound concerns the actual radial parameter of the hitting point. -/
theorem upper_span (hR : 2 ≤ R) :
    ∀ᶠ p : Params in 𝓝 0, ∀ Γ : Orbit, IsPeriodicOrbit p.field Γ →
      (∃ z ∈ Γ, 16*R^2 < q z) →
      ∀ X Y : ℝ, X^2 + Y^2 = 1 → 0 ≤ Y →
        ∃ L : ℝ, R/2 ≤ L ∧ (L*X,L*Y) ∈ Γ := by
  have hR₁ : 1 ≤ R := by linarith
  have hR' : 1/R ≤ 1 := (div_le_iff₀ (by linarith : 0 < R)).mpr (by linarith)
  filter_upwards [escape hR₁,level_arcs hR₁,upper_norm hR] with p he ha hn Γ hΓ hh X Y hxy hy
  obtain ⟨γ,T,m,h⟩ := exists_upperStart hΓ (he Γ hΓ hh).1
  obtain ⟨l,hl,r,hr,hlq,hrq,hlx,hrx,_,h₁⟩ := ha Γ hΓ hh γ T m h 1 ⟨hR',hR₁⟩
  have hly : (γ l).2 = 0 := by unfold q at hlq; linarith
  have hry : (γ r).2 = 0 := by unfold q at hrq; linarith
  rcases hy.eq_or_lt with hzero|hpos
  · subst Y
    rcases (show X = 1 ∨ X = -1 by
      apply or_iff_not_imp_left.mpr
      intro hx
      exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp
        (show (X-1)*(X+1) = 0 by nlinarith)).resolve_left (sub_ne_zero.mpr hx))) with e|e
    · refine ⟨(γ r).1,by linarith,?_⟩
      rw [e,mul_one,mul_zero,← hry,Prod.mk.eta]
      exact h.1.mem r
    · refine ⟨-(γ l).1,by linarith,?_⟩
      rw [e,mul_neg_one,neg_neg,mul_zero,← hly,Prod.mk.eta]
      exact h.1.mem l
  · have her : γ (r-T) = γ r := by simpa using (h.1.2.2.1 (r-T)).symm
    let f : ℝ → ℝ := fun t => X * (γ t).2 - Y * (γ t).1
    have hf : Continuous f :=
      (continuous_const.mul h.1.continuous.snd).sub (continuous_const.mul h.1.continuous.fst)
    have hfr : f (r-T) ≤ 0 := by
      simp only [f,her,hry,mul_zero,zero_sub,neg_nonpos]
      exact (mul_pos hpos (by linarith)).le
    have hfl : 0 ≤ f l := by
      simp only [f,hly,mul_zero,zero_sub,neg_nonneg]
      exact (mul_neg_of_pos_of_neg hpos (by linarith)).le
    obtain ⟨s,hs,heq⟩ := intermediate_value_Icc (show r-T ≤ l by linarith [hr.2,hl.1])
      hf.continuousOn (show (0:ℝ) ∈ Icc (f (r-T)) (f l) from ⟨hfr,hfl⟩)
    let L := (γ s).2 / Y
    have hq := h₁ _ hs
    have hL : 0 ≤ L := div_nonneg (by unfold q at hq; linarith) hpos.le
    have hz : (L*X,L*Y) = γ s := by
      apply Prod.ext
      · change (γ s).2 / Y * X = (γ s).1
        unfold f at heq
        field_simp
        linarith
      · exact div_mul_cancel₀ _ hpos.ne'
    have hsq := hn Γ hΓ hh _ (h.1.mem s) hq
    rw [← hz] at hsq
    simp only [mul_pow,← mul_add,hxy,mul_one] at hsq
    exact ⟨L,(sq_le_sq₀ (by linarith) hL).mp hsq,hz.symm ▸ h.1.mem s⟩

end CrossZero.Params
