module

public import CrossZero.OrdinaryProfile

@[expose] public section

/-! Coefficients selected by the zero-scale identities. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.UpperArc.Center
open Horizontal
variable {a k T G A : ℝ}

def massCoeff (x : Axes) := -mass (view x).1 (view x).2
def meanCoeff (x : Axes) := -firstMoment (view x).1 (view x).2
def posCoeff (x : Axes) := -factorN x.1.1.2 x.1.1.1.1.2 x.1.1.1.2
def slopeCoeff (x : Axes) := posCoeff x * slopeS x.1.1.2 x.1.1.1.1.2 x.1.1.1.2

lemma coefficients_c (hr : Regular k T) (ho : BothOrd (profile a k G A) T) :
    ContinuousAt massCoeff (origin a k T G A) ∧ ContinuousAt meanCoeff (origin a k T G A) ∧
    ContinuousAt posCoeff (origin a k T G A) ∧ ContinuousAt slopeCoeff (origin a k T G A) := by
  have ht : ContinuousAt (fun x : Axes => ((x.1.1.2,x.1.1.1.1.2),x.1.1.1.2))
      (origin a k T G A) := by fun_prop
  have hv := view_c hr a G A
  have hN : ContinuousAt posCoeff (origin a k T G A) :=
    ((hr.factorN_c a).comp_of_eq (f := fun x : Axes => ((x.1.1.2,x.1.1.1.1.2),x.1.1.1.2))
      ht rfl).neg
  exact ⟨((ho.safe.mass_c hr.E_pos.le).comp_of_eq (f := view) hv rfl).neg,
    ((ho.safe.firstMoment_c hr.E_pos.le).comp_of_eq (f := view) hv rfl).neg,hN,
    hN.mul ((hr.slopeS_c a).comp_of_eq (f := fun x : Axes =>
      ((x.1.1.2,x.1.1.1.1.2),x.1.1.1.2)) ht rfl)⟩

lemma leading_D {x : Axes} (hr : Regular (front x).1.k (front x).2)
    (ho : BothOrd (front x).1 (front x).2) :
    D₀ (view x).1 (view x).2 = x.2*massCoeff x + coef x*meanCoeff x := by
  rw [massCoeff,meanCoeff,view,ho.safe.D₀_eq hr.E_pos.le]
  simp only [front,A₀_profile,C₀_profile,coef]
  ring

lemma leading_N {x : Axes} (hr : Regular (front x).1.k (front x).2) :
    leadingN (front x).1 (front x).2 = x.2*posCoeff x + coef x*slopeCoeff x := by
  rw [hr.leadingN_one rfl]
  simp only [front,A₀_profile,C₀_profile,coef,slopeCoeff,posCoeff]
  change factorN x.1.1.2 x.1.1.1.1.2 x.1.1.1.2 * (-x.2 - _ *
    slopeS x.1.1.2 x.1.1.1.1.2 x.1.1.1.2) = _
  ring

lemma coeff_det (hr : Regular k T) (ho : BothOrd (profile a k G A) T) :
    let y := origin a k T G A
    massCoeff y < 0 ∧ 0 < massCoeff y*slopeCoeff y - meanCoeff y*posCoeff y := by
  have hh := ho.safe.firstMoment_lt hr.E_pos
  refine ⟨neg_neg_of_pos (ho.safe.mass_pos hr.E_pos),?_⟩
  have hn := mul_pos (hr.factorN_pos a) (sub_pos.mpr hh)
  simp only [massCoeff,slopeCoeff,meanCoeff,posCoeff,origin,basePt,slopeS]
  change 0 < -mass (profile a k G A) (E k T) *
    (-factorN a k T * S₁ a k (E k T)) - -firstMoment (profile a k G A) (E k T) * -factorN a k T
  convert hn using 1
  change _ = factorN a k T * (mass (profile a k G A) (E k T) *
    S₁ a k (E k T) - firstMoment (profile a k G A) (E k T))
  ring

end CrossZero.UpperArc.Center
