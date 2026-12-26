module

public import CrossZero.EntryDerivative

@[expose] public section

/-! Scalar identity for the logarithmic slope, separated from
all neighbourhood and domain assertions. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.Horizontal

def slopeDen (F G u L Ld P Pd : ℝ) :=
  L - Pd + P*Ld/L + L*u*G/F

lemma slope_algebra {F G u a L l P p y d : ℝ} (hf : F ≠ 0) (hu : u ≠ 0)
    (hl : L ≠ 0) (hp : P ≠ 0) (he : P*(y*a) = L*u) :
    y*(-d*((((G*a*u+F*a)*L+F*u*l)*P-F*u*L*p)/P^2/(F*u*L/P))) =
      -d*slopeDen F G u L (y*l) P (y*p)/P := by
  unfold slopeDen
  field_simp
  linear_combination -L*d*(F+G*u)*he

lemma log_slope {F U L P : ℝ → ℝ} {G a l p y d : ℝ}
    (hF : HasDerivAt F G (U y)) (hU : HasDerivAt U a y)
    (hL : HasDerivAt L l y) (hP : HasDerivAt P p y)
    (hf : F (U y) ≠ 0) (hu : U y ≠ 0) (hl : L y ≠ 0) (hp : P y ≠ 0)
    (he : P y*(y*a) = L y*U y) :
    ∃ r, HasDerivAt (fun t => -d*Real.log (F (U t)*U t*L t/P t)) r y ∧
      y*r = -d*slopeDen (F (U y)) G (U y) (L y) (y*l) (P y) (y*p)/P y := by
  have h := ((((hF.comp y hU).mul hU).mul hL).div hP hp).log
    (div_ne_zero (mul_ne_zero (mul_ne_zero hf hu) hl) hp)
  refine ⟨_,h.const_mul (-d),?_⟩
  simp only [Function.comp_apply,Pi.mul_apply,Pi.div_apply]
  exact slope_algebra hf hu hl hp he

end CrossZero.Horizontal
