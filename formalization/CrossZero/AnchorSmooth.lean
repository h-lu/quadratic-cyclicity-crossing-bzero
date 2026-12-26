module

public import CrossZero.AnchorRectangle

@[expose] public section

/-! Local smoothness of the two remaining equations on the graph.
Only the comparison equality on an open physical passage is used. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Cusp.Anchor
open Horizontal UpperArc UpperArc.Peak
open Transition (uL uR L_pos R_pos μ)
variable {β γ h s t l u δ ε M : ℝ} {p : Settings} {z : Zoom}
  {ι : Type*} {F : Filter ι} {Z : ι → Zoom} {T H B D : ι → ℝ}
variable {B₀ : ℝ} {N J : ℕ} {b : Chart (outer B₀) (8+1)} {w : Weight b (N+1)}
  {c v a : ℝ} {f : Shot w c v 1 J} {g : Shot w c v (-1) J}
open Mixed
variable {σ : Space → ℝ} {x : Plane} {n : ℕ}

namespace OnGraph
variable (r : OnGraph f g σ h x)
include r

lemma coordinates : ContDiffAt ℝ 1 (fun y => (P c σ h y,Q f σ h y)) x :=
  (P_c r.drift).prodMk (r.height.comp _ (X_c r.drift))

lemma eqD_c : ContDiffAt ℝ 1 (eqD f σ h) x :=
  ((D_analytic r.opened).of_le (by simp : (1:ℕ∞ω) ≤ ω)).comp x
    (f := fun y => (P c σ h y,Q f σ h y)) r.coordinates

lemma score_c : ContDiffAt ℝ 1 (score f σ h) x :=
  ((slope_analytic r.opened).of_le (by simp : (1:ℕ∞ω) ≤ ω)).comp x
    (f := fun y => (P c σ h y,Q f σ h y)) r.coordinates

lemma closes : ∀ᶠ y in 𝓝 x, (P c σ h y).f (Q f σ h y) = 0 := by
  filter_upwards [(X_c r.drift).continuousAt.eventually r.compare.disp,r.equation] with y he hg
  rw [X_actual f.exit.scale] at he
  exact he.trans hg

lemma agrees : ∀ᶠ y in 𝓝 x, h^2*eqD f σ h y = A f g h (X c σ h y) := by
  filter_upwards [(X_c r.drift).continuousAt.eventually r.compare.log] with y he
  rw [X_actual f.exit.scale,Params.D_factor] at he
  exact he

lemma triple (he : eqD f σ h x = 0) (hs : score f σ h x = 0) :
    Triple (P c σ h x) (Q f σ h x) := ⟨r.opened,r.closes.self_of_nhds,he,hs⟩

lemma rank : Rank (base (P c σ h x)) (vars (P c σ h x) (Q f σ h x)) := by
  have hh := r.compare.rank (sq_pos_of_pos r.scale).ne' r.fall.2.2.1 r.fall.2.1
    r.fall.1 r.fall.2.2.2
  rw [X_actual f.exit.scale] at hh
  exact hh

lemma action : DifferentiableAt ℝ (A f g h) (X c σ h x) := by
  have ho : ((X c σ h x).1.actual c).openTurn (f.top (X c σ h x)) := by
    rw [X_actual f.exit.scale];exact r.opened
  have hh : DifferentiableAt ℝ (fun z : Foot => (z.1.actual c,f.top z)) (X c σ h x) :=
    (((actual_c (r := 1) c).contDiffAt.comp _ contDiffAt_fst).differentiableAt one_ne_zero).prodMk
      r.compare.height
  have hv := ((D_analytic ho).differentiableAt (by simp)).comp (X c σ h x)
    (f := fun z : Foot => (z.1.actual c,f.top z)) hh
  apply (hv.const_mul (h^2)).congr_of_eventuallyEq
  filter_upwards [r.compare.log] with z hz
  rw [← hz,Params.D_factor];rfl

end OnGraph
end CrossZero.Cusp.Anchor
