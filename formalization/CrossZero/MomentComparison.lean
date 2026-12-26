module

public import CrossZero.MomentBounds

@[expose] public section

/-! At ordinary heights, the normalized second moment is bounded
above by Q² and below by a quantity growing at least linearly in Q. -/
noncomputable section
open Set Filter Topology Real MeasureTheory
namespace CrossZero.Melnikov

variable {S Q K D : ℝ}

lemma inv_cont : ContinuousOn (fun r : ℝ => 1/r) (Ioi 0) :=
  continuousOn_const.div continuousOn_id (fun _ h => ne_of_gt h)
lemma sq_cont : ContinuousOn (fun r : ℝ => r^2) (Ioi 0) := continuousOn_id.pow 2

lemma moment_upper (hQ : 64 ≤ Q) (hu : Q ≤ S) {w : ℝ → ℝ}
    (hw : ContinuousOn w (Ioi 0)) {C : ℝ} (h : ∀ r ∈ Icc (floorQ Q) Q, w r ≤ C) :
    moment S (V S Q) w ≤ C * mass S Q := by
  have hp : 0 < Q := by linarith
  have hl : floorQ Q ≤ Q := by linarith [floor_lt (show 1 < Q by linarith)]
  rw [mass,moment_trim hQ hu hw,moment_trim hQ hu continuousOn_const,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hl
    (density_integrable _ _ hw (floor_pos Q) hp)
    ((density_integrable _ _ continuousOn_const (floor_pos Q) hp).const_mul _) ?_
  intro r hr
  rw [density,density,one_mul,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (h _ hr) (width_nonneg _ _ _))
    ((floor_pos Q).trans_le hr.1).le

lemma second_upper (hQ : 64 ≤ Q) (hu : Q ≤ S) : second S Q ≤ Q^2 * mass S Q :=
  moment_upper hQ hu sq_cont (fun _ hr => pow_le_pow_left₀ ((floor_pos Q).trans_le hr.1).le hr.2 2)

lemma inverse_upper (hQ : 64 ≤ Q) (hu : Q ≤ S) : inverse S Q ≤ 1/floorQ Q * mass S Q :=
  moment_upper hQ hu inv_cont (fun _ hr => one_div_le_one_div_of_le (floor_pos Q) hr.1)

lemma inverse_nonneg (hQ : 64 ≤ Q) (hu : Q ≤ S) : 0 ≤ inverse S Q := by
  have hl : floorQ S ≤ S := by linarith [floor_lt (show 1 < S by linarith)]
  refine intervalIntegral.integral_nonneg hl ?_
  intro r hr
  have h := (floor_pos S).trans_le hr.1
  exact div_nonneg (mul_nonneg (one_div_pos.mpr h).le (width_nonneg _ _ _)) h.le

lemma moment_lower_on {a b C : ℝ} {w : ℝ → ℝ} (hS : 0 < S)
    (ha : floorQ S ≤ a) (hab : a ≤ b) (hb : b ≤ S) (hw : ContinuousOn w (Ioi 0))
    (hn : ∀ r > 0, 0 ≤ w r) (h : ∀ r ∈ Icc a b, C ≤ density S (V S Q) w r) :
    (b-a)*C ≤ moment S (V S Q) w := by
  have ha' := (floor_pos S).trans_le ha
  have hsub : 0 ≤ᵐ[volume.restrict (Ioc (floorQ S) S)] density S (V S Q) w := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hp := (floor_pos S).trans hr.1
    exact div_nonneg (mul_nonneg (hn _ hp) (width_nonneg _ _ _)) hp.le
  rw [← smul_eq_mul,← intervalIntegral.integral_const]
  exact (intervalIntegral.integral_mono_on hab intervalIntegrable_const
    (density_integrable _ _ hw ha' (ha'.trans_le hab)) h).trans
      (intervalIntegral.integral_mono_interval ha hab hb hsub (density_integrable _ _ hw (floor_pos S) hS))

lemma second_lower (hQ : 64 ≤ Q) (hu : Q ≤ S) :
    Q^2/1024 * √(2*Q) ≤ second S Q := by
  have hS : 0 < S := by linarith
  have hl : floorQ S ≤ Q/16 := by linarith [floor_lt (show 1 < S by linarith)]
  rw [show Q^2/1024 * √(2*Q) = (Q/8-Q/16)*(Q/16*(√(2*Q)/4)) by ring]
  refine moment_lower_on hS hl (by linarith) (by linarith) sq_cont (fun r _ => sq_nonneg r) ?_
  intro r hr
  have hp : 1 ≤ r := by linarith [hr.1]
  have hp' : 0 < r := by linarith
  rw [density,show r^2 * width S (V S Q) r / r = r*width S (V S Q) r by field_simp]
  exact mul_le_mul hr.1 (width_above hQ hu hp hr.2) (by positivity) hp'.le

lemma second_dominates (hQ : 64 ≤ Q) (hu : Q ≤ S) (hk : 0 ≤ K) (hb : 2048*K < Q) :
    K*mass S Q < second S Q := by
  have hp : 0 < Q := by linarith
  have h : 2*K*Q < Q^2/1024 := by nlinarith [mul_lt_mul_of_pos_right hb hp]
  exact (mul_le_mul_of_nonneg_left (mass_bound hQ hu) hk).trans_lt
    ((show K*(√(2*Q)*(2*Q)) < Q^2/1024*√(2*Q) by
      rw [show K*(√(2*Q)*(2*Q)) = 2*K*Q*√(2*Q) by ring]
      exact mul_lt_mul_of_pos_right h (by positivity)).trans_le (second_lower hQ hu))

lemma J_eq (hS : 0 < S) (Q K D : ℝ) :
    J S K D Q = second S Q - K * mass S Q - D * inverse S Q := by
  have he : weight K D = fun r => (1:ℝ)*(1*r^2 + (-K)*1) + (-D)*(1/r) := by
    funext r
    unfold weight
    ring
  have hc : ContinuousOn (fun r : ℝ => 1*r^2 + (-K)*1) (Ioi 0) := by fun_prop
  unfold J second mass inverse
  rw [he,moment_linear hS _ _ _ hc inv_cont,moment_linear hS _ _ _ sq_cont continuousOn_const]
  ring

end CrossZero.Melnikov
