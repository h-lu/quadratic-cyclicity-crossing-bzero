module

public import CrossZero.RadiusClosure

@[expose] public section

/-! Uniform two-point Taylor estimate, in the original norm. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Radius

theorem taylor {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {w : E}
    (h : ContDiffAt ℝ ω f w) : ∃ K : ℝ, 0 ≤ K ∧ ∃ r > 0, ∀ x ∈ ball w r, ∀ y ∈ ball w r,
      ‖f y - f x - fderiv ℝ f x (y-x)‖ ≤ K*‖y-x‖^2 := by
  obtain ⟨K,S,hS,hK⟩ := (h.fderiv_right (m := 1) (by simp)).exists_lipschitzOnWith
  have he := (h.eventually (by simp)).and (eventually_mem_set.mpr hS)
  obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨K,K.coe_nonneg,r,hr,fun x hx y hy => ?_⟩
  let T := ball w r ∩ closedBall x ‖y-x‖
  have hc : Convex ℝ T := (convex_ball w r).inter (convex_closedBall _ _)
  have hx' : x ∈ T := ⟨hx,mem_closedBall_self (norm_nonneg _)⟩
  have hy' : y ∈ T := ⟨hy,by rw [mem_closedBall,dist_eq_norm]⟩
  rw [sq,← mul_assoc]
  apply hc.norm_image_sub_le_of_norm_fderiv_le' _ _ hx' hy'
  · exact fun z hz => (hb hz.1).1.differentiableAt (by simp)
  · intro z hz
    have hd : ‖z-x‖ ≤ ‖y-x‖ := by rw [← dist_eq_norm]; exact hz.2
    exact (hK.norm_sub_le (hb hz.1).2 (hb hx).2).trans
      (mul_le_mul_of_nonneg_left hd K.coe_nonneg)

lemma separator_bound : ∃ K : ℝ, 0 ≤ K ∧ ∃ r > 0,
    ∀ x ∈ ball (X_B 0) r, ∀ y ∈ ball (X_B 0) r,
    sep y - sep x - fderiv ℝ sep x (y-x) ≤ K*‖y-x‖^2 := by
  obtain ⟨K,hK,r,hr,h⟩ := taylor sep_smooth
  exact ⟨K,hK,r,hr,fun x hx y hy => (le_abs_self _).trans (h x hx y hy)⟩

end CrossZero.Radius
