module

public import CrossZero.PoleFace

@[expose] public section

/-! Divide first in the linear defect, then in the quadratic
defect. These factors also make sense when either parameter is zero. -/
noncomputable section
open Set Filter Topology Real
open scoped ContDiff
namespace CrossZero.UpperArc.Pole
open Horizontal Equator
open Saddle hiding ref tip
open Peak (turnY turnY_c)
variable {a c v M s l : ℝ} {K : Set BasePoint} {N J : ℕ}
    {b : Chart K (8+1)} {w : Weight b (N+1)} {p : Settings} {x : Family}
variable {z : Zoom}
open Center Fiber Defect

def seed (a G A : ℝ) : Data := (origin a 1 0 G A,0)
def axisSlice (R : Data → ℝ) (x : Two Triple) := R ((x,0),0)
def lin (R : Data → ℝ) (x : Data) := divide (slice R) x.1
def quad (R : Data → ℝ) (x : Data) := divide (axisSlice R) x.1.1
def rest (R : Data → ℝ) (x : Data) := R (((x.1.1.1,0),0),0)

def Affine (R : Data → ℝ) (a m n : ℝ) : Prop :=
  (∀ G A, ContDiffAt ℝ 6 R (seed a G A)) ∧ ∀ G A, R (seed a G A) = G*n+A*m

lemma divide_affine {P : Type} {F : P × ℝ → ℝ} {p : P} {m n : ℝ}
    (h : ∀ t, F (p,t) = n+t*m) (t : ℝ) : divide F (p,t) = m := by
  have hd : HasDerivAt (fun t => F (p,t)) m 0 := by
    simp only [h]
    simpa only [one_mul] using (((hasDerivAt_id' (0:ℝ)).mul_const m).const_add n)
  by_cases ht : t = 0
  · subst t
    exact (ite_eq_left rfl).trans hd.deriv
  simp only [divide,ite_eq_right ht,h,zero_mul,add_zero,add_sub_cancel_left,mul_div_cancel_left₀ _ ht]

namespace Affine
variable {R : Data → ℝ} {m n : ℝ} (h : Affine R a m n)
include h

lemma lin0 (G A : ℝ) : lin R (seed a G A) = m :=
  divide_affine (F := slice R) (p := ((basePt 1 0,a),G)) (h.2 G) A

lemma quad0 (G A : ℝ) : quad R (seed a G A) = n := by
  apply divide_affine (F := axisSlice R) (p := (basePt 1 0,a)) (n := 0) _ G
  intro t
  simpa only [zero_mul,add_zero,zero_add] using! h.2 t 0

lemma smooth (G A : ℝ) :
    ContDiffAt ℝ 5 (lin R) (seed a G A) ∧ ContDiffAt ℝ 5 (quad R) (seed a G A) ∧
    ContDiffAt ℝ 5 (divide R) (seed a G A) := by
  have hf (u : ℝ) : ContDiffAt ℝ 6 (slice R) (origin a 1 0 G u) :=
    (h.1 G u).comp _ (f := fun x => (x,0)) (contDiffAt_id.prodMk contDiffAt_const)
  have hg (t : ℝ) : ContDiffAt ℝ 6 (axisSlice R) ((basePt 1 0,a),t) :=
    (h.1 t 0).comp ((basePt 1 0,a),t) (f := fun x => ((x,0),0))
      ((contDiffAt_id.prodMk contDiffAt_const).prodMk contDiffAt_const)
  have h₁ := divide_smooth (n := 4) (p := ((basePt 1 0,a),G)) (t := A) (hf A) (hf 0)
  have h₂ := divide_smooth (n := 4) (hg G) (hg 0)
  exact ⟨h₁.comp (seed a G A) (f := @Prod.fst Axes ℝ) contDiffAt_fst,
    h₂.comp (seed a G A) (f := fun x : Data => x.1.1) contDiffAt_fst.fst,
    divide_smooth_zero (p := origin a 1 0 G A) (n := 4) (h.1 G A)⟩

end Affine

lemma split_axes (R : Data → ℝ) (x : Data) :
    R x = x.1.2*lin R x + x.1.1.2*quad R x + x.2*divide R x + rest R x := by
  rw [lin,quad,divide_mul,divide_mul,divide_mul]
  unfold slice axisSlice rest
  ring

lemma affine_E (g : Shot w c v (-a) l J) : Affine (E₀ g) a l 1 := by
  refine ⟨E₀_c g,fun G A => ?_⟩
  rw [seed,E₀_face];ring

lemma affine_V (f : Leg w c v a) (g : Shot w c v (-a) l J) :
    Affine (V₀ f g) a (-g.f.A (tip (-a))) (g.f.A (tip (-a))*(2*l-a)) := by
  refine ⟨V₀_c f g,fun G A => ?_⟩
  rw [seed,V₀_face];ring

end CrossZero.UpperArc.Pole
