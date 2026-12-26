module

public import CrossZero.Homogeneous
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

@[expose] public section

/-! Local smooth coefficients can be cut off before rescaling. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Saddle

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {n : ℕ} {p : P}

lemma compact_extension {f : P → ℝ} (h : ContDiffAt ℝ n f p) :
    ∃ g : P → ℝ, ContDiff ℝ n g ∧ HasCompactSupport g ∧ g =ᶠ[𝓝 p] f := by
  obtain ⟨r,hr,hc⟩ := Metric.eventually_nhds_iff.mp (h.eventually (by simp))
  let b : ContDiffBump p := ⟨r/4,r/2,by positivity,by linarith⟩
  refine ⟨fun x => b x * f x, contDiff_iff_contDiffAt.mpr ?_, b.hasCompactSupport.mul_right, ?_⟩
  · intro x
    rcases lt_or_ge (dist x p) r with hx|hx
    · exact b.contDiffAt.mul (hc hx)
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    have hd : ContinuousAt (fun y => dist y p) x := by fun_prop
    filter_upwards [hd.eventually (lt_mem_nhds (show r/2 < dist x p by linarith))] with y hy
    exact mul_eq_zero_of_left (b.zero_of_le_dist hy.le) _
  · filter_upwards [b.eventuallyEq_one] with x hx
    exact (congrArg (· * f x) hx).trans (one_mul _)

end CrossZero.Saddle
