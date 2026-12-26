module

public import CrossZero.RadiusPositive

@[expose] public section

/-! A quantitative projection inequality in the full twelve-dimensional
Euclidean norm.  The final scalar product vanishes either by fixing
the coefficient or by the unrestricted stationarity equation. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Radius

lemma decompose (D β : ℝ) (z : Z) (Y : QuadField) :
    ‖Y-X_B (-D)‖^2 = ‖sym β z-X_B (-D)‖^2 + ‖Y-sym β z‖^2 +
      2*(dot (z-z₀) (project (Y-sym β z))+(D-β)*(Y.p20+β)) := by
  rw [QuadField.norm_sq_eq,QuadField.norm_sq_eq,QuadField.norm_sq_eq]
  simp [sym,X_B,dot,project,z₀,Z.p,Z.l,Z.v,Z.r,Z.t]
  ring

lemma decompose_normal {β : ℝ} (he : Equations β (foot β) (multiplier β))
    (D : ℝ) (Y : QuadField) (h : Y.p20 = -β ∨ parameter (locus β) = D) :
    ‖Y-X_B (-D)‖^2 = ‖closest β-X_B (-D)‖^2 + ‖Y-closest β‖^2 +
      2*multiplier β*normalValue β (foot β) (Y-closest β) := by
  rw [decompose D β (foot β),he.1,dot_smul,normalValue,QuadField.sub_p20]
  have ht : (closest β).p20 = -β := rfl
  rw [ht]
  unfold closest
  rcases h with h|h
  · rw [h]; ring
  change β - multiplier β * partialBeta β (foot β) = D at h
  rw [← h]
  ring

lemma compare_sq {x y d μ K v : ℝ} (hμ : 0 < μ) (hK : 2*μ*K < 1)
    (h : -v ≤ K*d^2) (he : y^2 = x^2+d^2+2*μ*v) (hd : d ≠ 0) : x^2 < y^2 := by
  have h₁ := mul_le_mul_of_nonneg_left h (show 0 ≤ 2*μ by positivity)
  have h₂ := mul_lt_mul_of_pos_right hK (sq_pos_of_ne_zero hd)
  linarith

theorem comparison : ∃ r > 0, ∀ᶠ β in 𝓝[>] (0:ℝ),
    sep (closest β) = 0 ∧ ∀ D : ℝ, ∀ Y ∈ ball (X_B 0) r,
      0 ≤ sep Y → (Y.p20 = -β ∨ parameter (locus β) = D) → Y ≠ closest β →
        ‖closest β-X_B (-D)‖ < ‖Y-X_B (-D)‖ := by
  obtain ⟨K,_,r,hr,hb⟩ := separator_bound
  have hm : Tendsto (fun β => 2*multiplier β*K) (𝓝 0) (𝓝 0) := by
    have hc : ContinuousAt (fun β => 2*multiplier β*K) 0 :=
      (continuousAt_const.mul multiplier_smooth.continuousAt).mul continuousAt_const
    simpa using hc.tendsto
  refine ⟨r,hr,?_⟩
  filter_upwards [multiplier_pos, (hm.eventually (gt_mem_nhds zero_lt_one)).filter_mono
    nhdsWithin_le_nhds, (closest_limit.eventually (ball_mem_nhds _ hr)).filter_mono
    nhdsWithin_le_nhds, solution.filter_mono nhdsWithin_le_nhds,
    (foot_limit.eventually sep_sym).filter_mono nhdsWithin_le_nhds,
    (foot_limit.eventually normal_deriv).filter_mono nhdsWithin_le_nhds] with β hμ hK hx he hs hn
  have hz : sep (closest β) = 0 := hs.trans he.2
  refine ⟨hz,fun D Y hy hp h hne => ?_⟩
  have hv := hb (closest β) hx Y hy
  rw [hz,show fderiv ℝ sep (closest β) (Y - closest β) =
    normalValue β (foot β) (Y-closest β) from hn _] at hv
  apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  exact compare_sq hμ hK (by linarith) (decompose_normal he D Y h)
    (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))

end CrossZero.Radius
