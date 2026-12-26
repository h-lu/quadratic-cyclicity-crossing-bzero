module

public import CrossZero.CornerAxis
public import CrossZero.PoleDivision

@[expose] public section

/-! Division on the bounded corner face. The three factors are
defined also on the axes; no selected radial direction is required. -/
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

def Affine (R : Data → ℝ) (m n : ℝ) : Prop :=
  (∀ G A, ContDiffAt ℝ 6 R (seed G A)) ∧ ∀ G A, R (seed G A) = R (seed 0 0)+G*n+A*m

namespace Affine
variable {R : Data → ℝ} {m n : ℝ} (h : Affine R m n)
include h

lemma lin0 (G A : ℝ) : lin R (seed G A) = m :=
  Pole.divide_affine (F := slice R) (p := ((basePt 0 0,(1:ℝ)),G)) (h.2 G) A

lemma quad0 (G A : ℝ) : quad R (seed G A) = n := by
  apply Pole.divide_affine (F := axisSlice R) (p := (basePt 0 0,(1:ℝ))) (n := R (seed 0 0)) _ G
  intro t
  simpa only [zero_mul,add_zero,zero_add] using! h.2 t 0

lemma smooth (G A : ℝ) :
    ContDiffAt ℝ 5 (lin R) (seed G A) ∧ ContDiffAt ℝ 5 (quad R) (seed G A) ∧
    ContDiffAt ℝ 5 (divide R) (seed G A) := by
  have hf (u : ℝ) : ContDiffAt ℝ 6 (slice R) (Center.origin 1 0 0 G u) :=
    (h.1 G u).comp _ (f := fun x => (x,0)) (contDiffAt_id.prodMk contDiffAt_const)
  have hg (t : ℝ) : ContDiffAt ℝ 6 (axisSlice R) ((basePt 0 0,(1:ℝ)),t) :=
    (h.1 t 0).comp ((basePt 0 0,(1:ℝ)),t) (f := fun x => ((x,0),0))
      ((contDiffAt_id.prodMk contDiffAt_const).prodMk contDiffAt_const)
  have h₁ := divide_smooth (n := 4) (p := ((basePt 0 0,(1:ℝ)),G)) (t := A) (hf A) (hf 0)
  have h₂ := divide_smooth (n := 4) (hg G) (hg 0)
  exact ⟨h₁.comp (seed G A) (f := @Prod.fst Axes ℝ) contDiffAt_fst,
    h₂.comp (seed G A) (f := fun x : Data => x.1.1) contDiffAt_fst.fst,
    divide_smooth_zero (p := Center.origin 1 0 0 G A) (n := 4) (h.1 G A)⟩

end Affine

end Pair
end CrossZero.UpperArc.Corner
