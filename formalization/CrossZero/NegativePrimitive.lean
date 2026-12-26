module

public import CrossZero.NegativeLimit
public import CrossZero.PowerMoments

@[expose] public section

/-! An exact recurrence for the two low moments on a negative slice.
The cubic primitive is differentiable even when its argument vanishes. -/
noncomputable section
open Set Filter Topology Real MeasureTheory
namespace CrossZero.Power.Negative

def coeff (d : ℝ) := (2*d+3)/(1+d)
def kernel (d e r : ℝ) := width (data d 0) e r / r
def tail (d l Q : ℝ) := ∫ r in l..top d, kernel d (pot d Q) r
def primitive (d e r : ℝ) := r ^ d * Melnikov.cubic (2*(e/r^d - (-1/d + r/(1+d))))

variable {d l Q e r : ℝ}

lemma width_eq (h : small d) (hr : 0 < r) (l e : ℝ) :
    width (data d l) e r = √(2*(e/r^d - (-1/d + r/(1+d)))) := by
  have hp := Real.rpow_pos_of_pos hr d
  rw [width,V,ite_eq_right (show (data d l).d ≠ 0 from h.1.ne'),poly_eq]
  change √(2 * (e - r^d * _) / r^d) = _
  congr 1
  field_simp

lemma kernel_int (d e : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (kernel d e) volume a b := by
  have hc : ContinuousOn (kernel d e) (Ioi 0) := fun r hr =>
    ((width_continuous hr _ _).div continuousAt_id (ne_of_gt hr)).continuousWithinAt
  exact (hc.mono (show uIcc a b ⊆ Ioi (0:ℝ) from
    fun _ h => (lt_min ha hb).trans_le h.1)).intervalIntegrable

lemma primitive_zero (h : small d) (hr : 0 < r) (he : e ≤ pot d r) :
    primitive d e r = 0 := by
  have hw := width_zero (S := data d 0) hr he
  rw [width_eq h hr] at hw
  rw [primitive,Melnikov.cubic,hw,mul_zero,mul_zero]

set_option maxHeartbeats 650000 in
lemma primitive_deriv (h : small d) (hr : 0 < r) (l e : ℝ) :
    HasDerivAt (primitive d e)
      (density (data d l) e (fun x => 2-coeff d*x) r - d*e*kernel d e r) r := by
  have hd := h.1
  have hp := Real.rpow_pos_of_pos hr d
  have hp' : 0 < 1+d := by linarith
  have hw : HasDerivAt (fun y : ℝ => y^d) (d*(r^d/r)) r := W_deriv (data d l) hr
  have hg := (((hasDerivAt_const r e).div hw hp.ne').sub
    (((hasDerivAt_id' r).div_const (1+d)).const_add (-1/d))).const_mul 2
  refine (hw.mul ((Melnikov.cubic_deriv _).comp r hg)).congr_deriv ?_
  rw [density,kernel,width_eq h hr,width_eq h hr]
  simp only [Function.comp_apply,Pi.sub_apply,Pi.div_apply,W,data,Melnikov.cubic,coeff]
  field_simp
  ring

theorem recurrence (h : small d) (hb : Band (data d l) Q) :
    coeff d * first (data d l) Q - 2 * mass (data d l) Q =
      d * (-pot d Q) * tail d l Q := by
  have hl : 0 < l := hb.basic.lp
  have hu : 0 < top d := by linarith [top_large h]
  have hlu : l ≤ top d := by
    have : l < 1/2 := hb.basic.lt
    linarith [top_large h]
  have hc : ContinuousOn (fun x : ℝ => 2-coeff d*x) (Ioi 0) := by fun_prop
  have hi := density_integrable (data d l) (pot d Q) hc hl hu
  have hk := (kernel_int d (pot d Q) hl hu).const_mul (d * pot d Q)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r hr => primitive_deriv h (hl.trans_le (show r ∈ Icc l (top d) from
      (uIcc_of_le hlu) ▸ hr).1) l (pot d Q)) (hi.sub hk)
  rw [primitive_zero h hu ((pot_neg h hb.pos hb.upper).le.trans_eq (pot_top h).symm),
    primitive_zero h hl (show pot d Q ≤ pot d l from hb.floor.le),
    intervalIntegral.integral_sub hi hk,intervalIntegral.integral_const_mul] at he
  change moment (data d l) (V (data d l) Q) (fun r => 2-coeff d*r) -
    d * pot d Q * tail d l Q = 0-0 at he
  rw [show (fun r => 2-coeff d*r) = (fun r => 2*(fun _ : ℝ => (1:ℝ)) r +
    (-coeff d)*id r) by funext r; simp [sub_eq_add_neg],
    moment_linear hb.basic.lp hu _ _ _ continuousOn_const continuousOn_id] at he
  unfold first mass
  linarith

theorem variation_formula (h : small d) (hb : Band (data d l) Q) (β D : ℝ) :
    A (data d l) (coeff d) (-2-β) (-D/(1-d)) Q =
      d*(-pot d Q)*tail d l Q - β*mass (data d l) Q + D*inverse (data d l) Q := by
  have hn : 1-d ≠ 0 := by linarith [h.2]
  have hu : 0 < (data d l).U := by change 0 < top d; linarith [top_large h]
  have he : damp (data d l) (coeff d) (-2-β) (-D/(1-d)) =
      fun r => 1*(coeff d*id r + (-2-β)*(fun _ : ℝ => (1:ℝ)) r) + D*(1/r) := by
    funext r
    simp only [damp,data,mul_div_cancel₀ _ hn,id_eq]
    ring
  have hc : ContinuousOn (fun r => coeff d*id r + (-2-β)*(fun _ : ℝ => (1:ℝ)) r)
      (Ioi 0) := by fun_prop
  rw [A,he,moment_linear hb.basic.lp hu _ _ _ hc inv_cont,
    moment_linear hb.basic.lp hu _ _ _ continuousOn_id continuousOn_const,← recurrence h hb]
  unfold first mass inverse
  ring

end CrossZero.Power.Negative
