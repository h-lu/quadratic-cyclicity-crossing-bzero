module

public import CrossZero.CornerDominance

@[expose] public section

/-! Only the upper estimate of the left section at nonpositive
quadratic defect is needed for the sign rule. -/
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

def LeftBound : Prop :=
  ∀ G A, ∃ B : Signal → ℝ, ContinuousAt B (ref G A) ∧
    ∀ᶠ q in 𝓝 (ref G A), h.Solves q.2 q.1 → h.valid (viewZ c q) → q.2.1.1.2 ≤ 0 →
      h.pl (viewZ c q) ≤ h.width (viewZ c q)*B q

lemma signs_of_bound (hb : h.LeftBound) : h.SignRule := by
  intro G A
  obtain ⟨B,hc,he⟩ := hb G A
  filter_upwards [he,h.width_control hc,h.nonneg_phase G A,h.F₁_d G A]
    with q hh hw hp hd hs hv
  have hm := fun hq => hw hv.1 (hh hs hv hq)
  exact ⟨fun hq => (hm hq).2,hp hs hv,fun hq hr =>
    sign_neg (div_pos (hm hq).1 (hd hv.1).1) hq hr hs.2.2⟩

end Pair
end CrossZero.UpperArc.Corner
