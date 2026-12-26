module

public import CrossZero.CornerEdgeControl

@[expose] public section

/-! No unresolved analytic hypotheses. The upper bound covers both
signs of k including the endpoint and both signs of the tilt. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Corner
open Horizontal Fiber Saddle
variable {c s t u v a w κ y : ℝ} {p : Settings} {x : Family} {z : Zoom}

variable {K : Set BasePoint} {N : ℕ} {b : Chart K (8+1)}
  {W : Weight b (N+1)} {M : ℝ}
open Peak (atTime)

open Center
open Peak (onAxis zoom_onAxis adjustTime)
open Pole (lin quad rest split_axes axisSlice)
namespace Pair
variable (h : Pair W c v) {G₀ A₀ : ℝ} {y : Data}
variable {q : Signal} {R : Signal → ℝ} {n : ℕ}

theorem left_bound : h.LeftBound := by
  intro G A
  let B := fun q => max (h.leftLimit q) (h.rightLimit q)
  have hc : ContinuousAt B (ref G A) := (h.leftLimit_c G A).max (h.rightLimit_c G A)
  refine ⟨fun q => B q + h.leftSlope h.edgeTime (viewZ c q),
    hc.add (pullZ (h.edgeSlope_c G A) c).continuousAt,?_⟩
  filter_upwards [h.bound_le G A,h.bound_gt G A] with q hl hr hs hv hg
  have he : h.edgeValue (viewZ c q) ≤ h.width (viewZ c q)*B q := by
    have hw := (h.width_pos hv.1).le
    rcases le_or_gt 0 (K₀ q.2) with hk|hk
    · exact (hl hv.1 hg hk).trans (mul_le_mul_of_nonneg_left (le_max_left ..) hw)
    exact (hr hs hv hg hk).trans (mul_le_mul_of_nonneg_left (le_max_right ..) hw)
  rw [h.from_edge,mul_add]
  exact add_le_add_left he _

theorem signs : h.SignRule := h.signs_of_bound h.left_bound
theorem bounded : h.Bounded := h.of_signs h.signs

end Pair

theorem full_direction : Direction := direction fun g => g.bounded

end CrossZero.UpperArc.Corner

namespace CrossZero

theorem uniform_upper : UniformUpper :=
  UpperArc.Corner.upper UpperArc.Corner.drift UpperArc.Corner.full_direction

end CrossZero
