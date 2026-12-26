module

public import CrossZero.ScaleDivision

@[expose] public section

/-! The limiting linear coefficients persist, with continuous
corrections, on the positive-scale cone and with an extra drift term. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.UpperArc.Center
open Fiber
variable {a k T G A : ℝ} {R : Data → ℝ} {U V : Axes → ℝ} {p : Axes}

def slice (R : Data → ℝ) (x : Axes) := R (x,0)

structure FormAt (R : Data → ℝ) (U V : Axes → ℝ) (p : Axes) : Prop where
  smooth : ContDiffAt ℝ 4 R (p,0)
  zero : Vanishes (slice R) p
  lead : LinearFace (slice R) U V p

def Coeffs (R : Data → ℝ) (p : Axes) (u v : ℝ) :=
  ∃ P Q W : Data → ℝ, ContinuousAt P (p,0) ∧ ContinuousAt Q (p,0) ∧ ContinuousAt W (p,0) ∧
    P (p,0) = u ∧ Q (p,0) = v ∧
    ∀ᶠ x in 𝓝 (p,(0:ℝ)), 0 < rad x.1 → R x = x.1.2 * P x + coef x.1 * Q x + x.2 * W x

lemma FormAt.radial_c (h : FormAt R U V (origin a k T G A)) :
    ContDiffAt ℝ 3 (radial (slice R)) (origin a k T G A) :=
  Center.radial_c (h.smooth.comp _ (f := fun x => (x,0)) (contDiffAt_id.prodMk contDiffAt_const))

theorem FormAt.expand (h : FormAt R U V (origin a k T G A))
    (h₀ : FormAt R U V (origin a k T 0 0))
    (hu : ContinuousAt U (origin a k T G A)) (hv : ContinuousAt V (origin a k T G A)) :
    Coeffs R (origin a k T G A) (U (origin a k T G A)) (V (origin a k T G A)) := by
  let p := origin a k T G A
  obtain ⟨L,H,hL,hH,he⟩ := decompose_axes h.radial_c h₀.radial_c (h.zero.radial h.lead)
    (h₀.zero.radial h₀.lead)
  have hr := (rad_c (n := 1)).continuous.continuousAt (x := p)
  have hP := (hu.add (hr.mul hL)).comp (x := (p,(0:ℝ))) (f := Prod.fst) continuousAt_fst
  have hQ := (hv.add (hr.mul hH)).comp (x := (p,(0:ℝ))) (f := Prod.fst) continuousAt_fst
  refine ⟨fun x => U x.1 + rad x.1*L x.1,fun x => V x.1 + rad x.1*H x.1,divide R,
    hP,hQ,(divide_smooth_zero (n := 2) h.smooth).continuousAt,by simp,by simp,?_⟩
  filter_upwards [continuousAt_fst.eventually he,continuousAt_fst.eventually h.lead] with x hx hf hr'
  have hh := radial_mul (slice R) x.1
  rw [hx hr',hf] at hh
  change rad x.1 * _ = R (x.1,0) - _ at hh
  rw [divide_mul]
  linear_combination -hh

end CrossZero.UpperArc.Center
