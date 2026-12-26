module

public import CrossZero.MomentAlgebra

@[expose] public section

/-! Elementary estimates with explicit numerical constants. The
normalization by √(2Q) is the same in the upper and lower estimates. -/
noncomputable section
open Set Filter Topology Real MeasureTheory
namespace CrossZero.Melnikov

variable {S Q r : ℝ} {w : ℝ → ℝ}

def mass (S Q : ℝ) := moment S (V S Q) (fun _ => 1)
def second (S Q : ℝ) := moment S (V S Q) (fun r => r^2)
def inverse (S Q : ℝ) := moment S (V S Q) (fun r => 1/r)

lemma floor_le (h : Q ≤ S) : floorQ S ≤ floorQ Q := exp_le_exp.mpr (by linarith)
lemma floor_pos (Q : ℝ) : 0 < floorQ Q := exp_pos _

lemma V_nonneg (hS : 1 < S) (hr : 0 < r) (hu : r ≤ S) : 0 ≤ V S r := by
  have h := log_le_sub_one_of_pos (half_pos hr)
  rw [log_div hr.ne' (by norm_num)] at h
  linarith [V_lower hS hr.le hu,log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]

lemma V_large (hQ : 64 ≤ Q) (hu : Q ≤ S) : Q/4 ≤ V S Q := by
  have hp : 0 < Q := by linarith
  have h := log_le_sub_one_of_pos (show 0 < Q/8 by positivity)
  rw [log_div hp.ne' (by norm_num)] at h
  linarith [V_lower (show 1 < S by linarith) hp.le hu,
    log_le_sub_one_of_pos (show (0:ℝ)<8 by norm_num),V_high hQ hu]

lemma width_le (hQ : 64 ≤ Q) (hu : Q ≤ S) (hr : 0 < r) (h : r ≤ S) :
    width S (V S Q) r ≤ √(2*Q) :=
  sqrt_le_sqrt (by
    have hs : 1 < S := by linarith
    linarith [V_upper hs Q, log_nonneg (show 1 ≤ Q by linarith), V_nonneg hs hr h])

lemma width_above (hQ : 64 ≤ Q) (hu : Q ≤ S) (hr : 1 ≤ r) (h : r ≤ Q/8) :
    √(2*Q)/4 ≤ width S (V S Q) r := by
  have hS : 1 < S := by linarith
  have hn : 0 ≤ 2*Q := by linarith
  apply (Real.le_sqrt (by positivity) (by linarith [V_large hQ hu,V_upper hS r,log_nonneg hr])).mpr
  rw [div_pow,Real.sq_sqrt hn]
  linarith [V_large hQ hu,V_upper hS r,log_nonneg hr]

lemma moment_trim (hQ : 64 ≤ Q) (hu : Q ≤ S) (hw : ContinuousOn w (Ioi 0)) :
    moment S (V S Q) w = ∫ r in floorQ Q..Q, density S (V S Q) w r := by
  have h : 1 < Q := by linarith
  have hS : 1 < S := by linarith
  have hf : V S Q ≤ V S (floorQ Q) := by
    have h₁ := V_lower hS (floor_pos Q).le (show floorQ Q ≤ S by linarith [floor_lt h])
    rw [show log (floorQ Q) = -(Q+1) from log_exp _] at h₁
    linarith [V_upper hS Q,log_nonneg h.le,floor_pos Q]
  have he : (∫ r in floorQ S..floorQ Q, density S (V S Q) w r) = 0 := by
    have hz : ∀ r ∈ uIcc (floorQ S) (floorQ Q), density S (V S Q) w r = 0 := by
      rw [uIcc_of_le (floor_le hu)]
      intro r hr
      have hr' := (floor_pos S).trans_le hr.1
      have hv := (below_antitone hS).antitoneOn ⟨hr',hr.2.trans (floor_lt h).le⟩
        ⟨floor_pos Q,(floor_lt h).le⟩ hr.2
      rw [density,width_zero (hf.trans hv),mul_zero,zero_div]
    rw [intervalIntegral.integral_congr hz]
    simp
  have hh := intervalIntegral.integral_add_adjacent_intervals
    (density_integrable S (V S Q) hw (floor_pos S) (floor_pos Q))
    (density_integrable S (V S Q) hw (floor_pos Q) (show 0 < Q by linarith))
  rw [he,zero_add] at hh
  rw [← prim_upper hQ hu hw,prim,hh]

lemma mass_bound (hQ : 64 ≤ Q) (hu : Q ≤ S) : mass S Q ≤ √(2*Q) * (2*Q) := by
  have hp : 0 < Q := by linarith
  have hl : floorQ Q ≤ Q := by linarith [floor_lt (show 1 < Q by linarith)]
  have hc : ContinuousOn (fun r : ℝ => 1/r) (uIcc (floorQ Q) Q) :=
    continuousOn_const.div continuousOn_id (fun _ h => ne_of_gt
      ((floor_pos Q).trans_le ((uIcc_of_le hl) ▸ h : _ ∈ Icc (floorQ Q) Q).1))
  rw [mass,moment_trim hQ hu continuousOn_const]
  refine (intervalIntegral.integral_mono_on hl
    (density_integrable S (V S Q) continuousOn_const (floor_pos Q) hp)
    (hc.intervalIntegrable.const_mul (√(2*Q))) ?_).trans ?_
  · intro r hr
    have hr' := (floor_pos Q).trans_le hr.1
    rw [density,one_mul,← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right (width_le hQ hu hr' (hr.2.trans hu)) hr'.le
  rw [intervalIntegral.integral_const_mul,integral_one_div
    (by rw [uIcc_of_le hl]; exact fun h => (floor_pos Q).not_ge h.1),
    log_div hp.ne' (floor_pos Q).ne',floorQ,log_exp]
  exact mul_le_mul_of_nonneg_left (by linarith [log_le_sub_one_of_pos hp]) (sqrt_nonneg _)

end CrossZero.Melnikov
