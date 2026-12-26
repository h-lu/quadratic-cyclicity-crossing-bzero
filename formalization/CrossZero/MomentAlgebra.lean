module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import CrossZero.SignRealization

@[expose] public section

/-! Algebra of the reversible integrals. The force moment is an
exact differential, including at the endpoints where the square
root alone need not be differentiable. -/
noncomputable section
open Set Filter Topology Real
namespace CrossZero.Melnikov

def cubic (u : ℝ) := u*√u
lemma cubic_deriv (u : ℝ) : HasDerivAt cubic (3/2*√u) u := by
  rcases lt_trichotomy u 0 with h|rfl|h
  · rw [sqrt_eq_zero_of_nonpos h.le,mul_zero]
    apply (hasDerivAt_const u (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with r hr
    rw [cubic,sqrt_eq_zero_of_nonpos (le_of_lt hr),mul_zero]
  · rw [sqrt_zero,mul_zero,hasDerivAt_iff_tendsto_slope]
    have ht : Tendsto Real.sqrt (𝓝[≠] 0) (𝓝 0) := by
      simpa using (Real.continuous_sqrt.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := ({0}:Set ℝ)ᶜ))
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    change r ≠ 0 at hr
    rw [slope_def_field,cubic,cubic,zero_mul,sub_zero,sub_zero,mul_div_cancel_left₀ _ hr]
  · have hh := sqrt_pos.mpr h
    refine ((hasDerivAt_id' u).mul (Real.hasDerivAt_sqrt h.ne')).congr_deriv ?_
    field_simp
    nlinarith [Real.sq_sqrt h.le]

variable {S Q e K D : ℝ} {u v : ℝ → ℝ}

lemma force_cont (S : ℝ) : Continuous (force S) := by unfold force; fun_prop

lemma force_primitive (S e : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun y => cubic (2*(e-V S y))/3) (density S e (force S) r) r := by
  have h := ((V_deriv S hr).const_sub e).const_mul 2
  refine (((cubic_deriv _).comp r h).div_const 3).congr_deriv ?_
  unfold density width
  field_simp

lemma force_zero (hQ : 64 ≤ Q) (hu : Q ≤ S) :
    moment S (V S Q) (force S) = 0 := by
  have hs : 1 < S := by linarith
  have hl : 0 < floorQ S := exp_pos _
  have hh : floorQ S ≤ S := by linarith [floor_lt hs]
  have hf : V S Q < V S (floorQ S) := (V_high_upper hQ hu).trans_lt (V_floor hs)
  have ht := (V_strictMono S).monotoneOn (show Q ∈ Icc (2:ℝ) S from ⟨by linarith,hu⟩)
    (show S ∈ Icc (2:ℝ) S from ⟨by linarith,le_rfl⟩) hu
  have hi := density_integrable S (V S Q) (force_cont S).continuousOn hl (show 0 < S by linarith)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r hr =>
    force_primitive S (V S Q) (show 0 < r from hl.trans_le ((uIcc_of_le hh) ▸ hr : r ∈ Icc (floorQ S) S).1)) hi
  unfold moment prim
  rw [he]
  simp only [cubic,sqrt_eq_zero_of_nonpos (by linarith : 2*(V S Q - V S S) ≤ 0),
    sqrt_eq_zero_of_nonpos (by linarith : 2*(V S Q - V S (floorQ S)) ≤ 0),
    mul_zero,zero_div,sub_zero]

lemma moment_linear (hS : 0 < S) (e a b : ℝ)
    (hu : ContinuousOn u (Ioi 0)) (hv : ContinuousOn v (Ioi 0)) :
    moment S e (fun r => a * u r + b * v r) =
      a * moment S e u + b * moment S e v := by
  have hl : 0 < floorQ S := exp_pos _
  have hu' := (density_integrable S e hu hl hS).const_mul a
  have hv' := (density_integrable S e hv hl hS).const_mul b
  have h : density S e (fun r => a * u r + b * v r) =
      fun r => a * density S e u r + b * density S e v r := by
    funext r
    unfold density
    ring
  unfold moment prim
  rw [h,intervalIntegral.integral_add hu' hv',intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]

def weight (K D r : ℝ) := r^2 - K - D/r

lemma weight_cont (K D : ℝ) : ContinuousOn (weight K D) (Ioi 0) := by
  unfold weight
  exact ((continuousOn_id.pow 2).sub continuousOn_const).sub
    (continuousOn_const.div continuousOn_id (fun _ h => ne_of_gt h))

def J (S K D Q : ℝ) := moment S (V S Q) (weight K D)

theorem A_eq_J (hQ : 64 ≤ Q) (hu : Q ≤ S) (K D : ℝ) :
    A S 1 (-1-c S*K) (c S*D) Q = c S * J S K D Q := by
  have he : damp 1 (-1-c S*K) (c S*D) = fun r => (-1)*force S r + c S*weight K D r := by
    funext r
    unfold damp force weight
    ring
  rw [A,he,moment_linear (by linarith : 0 < S) _ _ _
    (force_cont S).continuousOn (weight_cont _ _),force_zero hQ hu,mul_zero,zero_add]
  rfl

end CrossZero.Melnikov
