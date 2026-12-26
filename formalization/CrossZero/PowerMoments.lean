module

public import CrossZero.PowerOval
public import CrossZero.MomentAlgebra

@[expose] public section

/-! Algebra and comparison of the moments for d = -2B. -/
noncomputable section
open Set Filter Topology Real MeasureTheory
namespace CrossZero.Power

def mass (S : Data) (Q : ℝ) := moment S (V S Q) (fun _ => 1)
def first (S : Data) (Q : ℝ) := moment S (V S Q) id
def inverse (S : Data) (Q : ℝ) := moment S (V S Q) (fun r => 1/r)
def weight (K D r : ℝ) := r - K - D/r
def J (S : Data) (K D Q : ℝ) := moment S (V S Q) (weight K D)
variable {S : Data} {Q r a b e K D C : ℝ} {w u v : ℝ → ℝ}

lemma inv_cont : ContinuousOn (fun r : ℝ => 1/r) (Ioi 0) :=
  continuousOn_const.div continuousOn_id (fun _ h => ne_of_gt h)

lemma weight_cont (K D : ℝ) : ContinuousOn (weight K D) (Ioi 0) := by
  unfold weight
  exact (continuousOn_id.sub continuousOn_const).sub
    (continuousOn_const.div continuousOn_id (fun _ h => ne_of_gt h))

lemma moment_linear (hl : 0 < S.l) (hU : 0 < S.U) (e a b : ℝ)
    (hu : ContinuousOn u (Ioi 0)) (hv : ContinuousOn v (Ioi 0)) :
    moment S e (fun r => a * u r + b * v r) =
      a * moment S e u + b * moment S e v := by
  have hu' := (density_integrable S e hu hl hU).const_mul a
  have hv' := (density_integrable S e hv hl hU).const_mul b
  have h : density S e (fun r => a * u r + b * v r) =
      fun r => a * density S e u r + b * density S e v r := by
    funext r
    unfold density
    ring
  unfold moment prim
  rw [h,intervalIntegral.integral_add hu' hv',intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]

lemma J_eq (hl : 0 < S.l) (hU : 0 < S.U) (Q K D : ℝ) :
    J S K D Q = first S Q - K * mass S Q - D * inverse S Q := by
  have he : weight K D = fun r => (1:ℝ)*(1*id r + (-K)*1) + (-D)*(1/r) := by
    funext r
    unfold weight id
    ring
  have hc : ContinuousOn (fun r : ℝ => 1*id r + (-K)*1) (Ioi 0) := by fun_prop
  unfold J first mass inverse
  rw [he,moment_linear hl hU _ _ _ hc inv_cont,
    moment_linear hl hU _ _ _ continuousOn_id continuousOn_const]
  ring

lemma A_eq_J (hd : S.d ≠ 1) (Q K D : ℝ) :
    A S 1 (-K) (D/(1-S.d)) Q = J S K D Q := by
  have he : damp S 1 (-K) (D/(1-S.d)) = weight K D := by
    funext r
    rw [damp,weight,mul_div_cancel₀ _ (sub_ne_zero.mpr hd.symm)]
    ring
  rw [A,he,J]

lemma density_nn (hr : 0 < r) (hp : 0 ≤ w r) : 0 ≤ density S e w r :=
  div_nonneg (mul_nonneg (mul_nonneg (W_pos S hr).le hp) (width_nonneg _ _ _)) hr.le

lemma inverse_nonneg (hl : 0 < S.l) (hu : S.l ≤ S.U) (Q : ℝ) : 0 ≤ inverse S Q := by
  refine intervalIntegral.integral_nonneg hu ?_
  intro r hr
  exact density_nn (hl.trans_le hr.1) (one_div_pos.mpr (hl.trans_le hr.1)).le

lemma piece_lower {f : ℝ → ℝ} {l U : ℝ} (ha : l ≤ a) (hab : a ≤ b) (hb : b ≤ U)
    (hi : IntervalIntegrable f volume l U)
    (hn : ∀ r ∈ Icc l U, 0 ≤ f r) (h : ∀ r ∈ Icc a b, C ≤ f r) :
    (b-a)*C ≤ ∫ r in l..U, f r := by
  have hsub : 0 ≤ᵐ[volume.restrict (Ioc l U)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact hn r (Ioc_subset_Icc_self hr)
  have hi' := hi.mono_set (show uIcc a b ⊆ uIcc l U by
    rw [uIcc_of_le hab,uIcc_of_le (ha.trans (hab.trans hb))]
    exact Icc_subset_Icc ha hb)
  rw [← smul_eq_mul,← intervalIntegral.integral_const]
  exact (intervalIntegral.integral_mono_on hab intervalIntegrable_const hi' h).trans
    (intervalIntegral.integral_mono_interval ha hab hb hsub hi)

lemma moment_lower_on (hl : 0 < S.l) (ha : S.l ≤ a) (hab : a ≤ b) (hb : b ≤ S.U)
    (hw : ContinuousOn w (Ioi 0)) (hn : ∀ r > 0, 0 ≤ w r)
    (h : ∀ r ∈ Icc a b, C ≤ density S (V S Q) w r) :
    (b-a)*C ≤ moment S (V S Q) w :=
  piece_lower ha hab hb (density_integrable S _ hw hl (hl.trans_le (ha.trans (hab.trans hb))))
    (fun _ hr => density_nn (hl.trans_le hr.1) (hn _ (hl.trans_le hr.1))) h

lemma moment_upper (hl : 0 < S.l) (hu : S.l ≤ S.U) (hw : ContinuousOn w (Ioi 0))
    (h : ∀ r ∈ Icc S.l S.U, V S r < V S Q → w r ≤ C) :
    moment S (V S Q) w ≤ C * mass S Q := by
  have hh := hl.trans_le hu
  unfold moment mass prim
  rw [moment,prim,← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hu
    (density_integrable _ _ hw hl hh)
    ((density_integrable _ _ continuousOn_const hl hh).const_mul _) ?_
  intro r hr
  have hp := hl.trans_le hr.1
  by_cases hv : V S r < V S Q
  · unfold density
    rw [mul_one,mul_div_assoc' C,← mul_assoc, mul_comm C]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (h _ hr hv) (W_pos S hp).le) (width_nonneg _ _ _)) hp.le
  simp only [density,width_zero hp (le_of_not_gt hv),mul_zero,zero_div,le_refl]

end CrossZero.Power
