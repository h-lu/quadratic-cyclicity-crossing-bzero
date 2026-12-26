module

public import CrossZero.RadiusScalar

@[expose] public section

/-! Signs on the positive side of the crossing. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Radius

private lemma inverse_deriv {F G : Space → Space} (hF : ContDiff ℝ 1 F)
    (hG : ContDiffAt ℝ ω G 0) (h₀ : G 0 = seed) (he : ∀ᶠ x in 𝓝 0, F (G x) = x) :
    ∃ u, HasDerivAt (fun b => G (target b)) u 0 ∧ fderiv ℝ F seed u = (1,0,0) := by
  have hc : ContDiffAt ℝ ω (fun b => G (target b)) 0 :=
    hG.comp (f := target) (0:ℝ) target_smooth.contDiffAt
  have hd := (hc.differentiableAt (by simp)).hasDerivAt
  have ht : HasDerivAt target (1,0,0) 0 :=
    (hasDerivAt_id' (0:ℝ)).prodMk ((hasDerivAt_const _ (0:Z)).prodMk (hasDerivAt_const _ (0:ℝ)))
  have hf : HasFDerivAt F (fderiv ℝ F seed) (G (target 0)) := by
    rw [target_zero,h₀]
    exact (hF.differentiable one_ne_zero _).hasFDerivAt
  exact ⟨_,hd,(hf.comp_hasDerivAt 0 hd).unique (ht.congr_of_eventuallyEq
    (ht.continuousAt.tendsto.eventually he))⟩

lemma multiplier_deriv : HasDerivAt multiplier 1 0 := by
  obtain ⟨u,h,hu⟩ := inverse_deriv system_smooth back_smooth back_zero system_back
  refine (secondD (secondD h)).congr_deriv ?_
  rw [system_diff] at hu
  rcases u with ⟨b,⟨p,l,v,r,t⟩,c⟩
  simp [Z.v] at hu
  dsimp
  grind

lemma root_deriv : HasDerivAt root (1/2) 0 := by
  obtain ⟨u,h,hu⟩ := inverse_deriv full_smooth free_smooth free_zero full_free
  refine (firstD h).congr_deriv ?_
  rw [full_diff] at hu
  rcases u with ⟨b,⟨p,l,v,r,t⟩,c⟩
  simp [Z.v] at hu
  dsimp
  grind

lemma positive_right {f : ℝ → ℝ} {c : ℝ} (h : HasDerivAt f c 0)
    (he : f 0 = 0) (hc : 0 < c) : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < f t := by
  filter_upwards [h.tendsto_slope_zero_right.eventually (lt_mem_nhds hc),
    self_mem_nhdsWithin] with t h₁ h₂
  change 0 < t at h₂
  simp [he,inv_mul_eq_div] at h₁
  exact (div_pos_iff_of_pos_right h₂).mp h₁

lemma multiplier_pos : ∀ᶠ β in 𝓝[>] (0:ℝ), 0 < multiplier β :=
  positive_right multiplier_deriv multiplier_zero zero_lt_one

lemma root_pos : ∀ᶠ D in 𝓝[>] (0:ℝ), 0 < root D :=
  positive_right root_deriv root_zero (by norm_num)

lemma root_limit : Tendsto root (𝓝 0) (𝓝 0) := by
  simpa using root_smooth.continuousAt.tendsto

lemma root_right : Tendsto root (𝓝[>] 0) (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨root_limit.mono_left nhdsWithin_le_nhds,root_pos⟩

lemma foot_limit : Tendsto (fun β => (β,foot β)) (𝓝 0) (𝓝 (0,z₀)) :=
  tendsto_id.prodMk_nhds (by simpa using foot_smooth.continuousAt.tendsto)

lemma closest_limit : Tendsto closest (𝓝 0) (𝓝 (X_B 0)) := sym_limit.comp foot_limit

end CrossZero.Radius
