module

public import CrossZero.TwinError

@[expose] public section

/-! Positive factor and the divided bracket. At simultaneous
contact the coefficient of a has strictly positive height derivative. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc

lemma Regular.factorN_smooth {k T : ℝ} (h : Regular k T) (a : ℝ) (n : ℕ) :
    ContDiffAt ℝ (n+1:ℕ) (fun q : Triple => factorN q.1.1 q.1.2 q.2) ((a,k),T) := by
  have hr := (h.foot_c (-a) n).comp ((a,k),T)
    (f := fun q : Triple => ((-q.1.1,q.1.2),q.2)) (by fun_prop)
  have hl := h.foot_c a n
  exact ((hr.add hl).mul (contDiffAt_fst.snd.add (hr.mul hl))).div
    (show ContDiffAt ℝ (n+1:ℕ) (fun q : Triple => base q.1.2 q.2) ((a,k),T) by
      unfold base;fun_prop) h.2.ne'

lemma Regular.slopeS_smooth {k T : ℝ} (h : Regular k T) (a : ℝ) (n : ℕ) :
    ContDiffAt ℝ (n+1:ℕ) (fun q : Triple => slopeS q.1.1 q.1.2 q.2) ((a,k),T) := by
  have hi := (h.E_c (n+1)).comp ((a,k),T)
    (f := fun q : Triple => (q.1.2,q.2)) (contDiffAt_fst.snd.prodMk contDiffAt_snd)
  exact (S₁_smooth a k h.E_pos n).comp ((a,k),T) (f := fun q : Triple => (q.1,E q.1.2 q.2))
    (contDiffAt_fst.prodMk hi)

lemma Regular.slopeS_deriv {k T : ℝ} (h : Regular k T) (a : ℝ) :
    0 < deriv (slopeS a k) T := by
  have hi := ((S₁_deriv a k h.E_pos).differentiableAt.hasDerivAt).comp T h.E_deriv
  exact hi.deriv.trans_gt (mul_pos (S₁_positive_deriv a k h.E_pos) (one_div_pos.mpr h.2))

namespace Twin
open Horizontal Saddle
variable {a k β γ T : ℝ} {x : Data}

def shape (x : Data) : Triple := ((tilt x,K x),height x)
def mult (x : Data) := factorN (tilt x) (K x) (height x)
def tiltWeight (x : Data) := (K x-G x)*slopeS (tilt x) (K x) (height x)-1
def lead (x : Data) := -coeff x+tilt x*tiltWeight x

@[fun_prop] lemma shape_c {n : ℕ∞ω} : ContDiff ℝ n shape := by
  unfold shape tilt K height;fun_prop

lemma mult_pos (h : Regular (K x) (height x)) : 0 < mult x := h.factorN_pos _

lemma mult_c (h : Regular (K x) (height x)) (n : ℕ) :
    ContDiffAt ℝ (n+1:ℕ) mult x :=
  (h.factorN_smooth (tilt x) n).comp _ (f := shape) shape_c.contDiffAt

lemma tiltWeight_c (h : Regular (K x) (height x)) (n : ℕ) :
    ContDiffAt ℝ (n+1:ℕ) tiltWeight x := by
  have hi := (h.slopeS_smooth (tilt x) n).comp x (f := shape) shape_c.contDiffAt
  exact (((show ContDiffAt ℝ (n+1:ℕ) (fun x => K x-G x) x by unfold K G;fun_prop).mul hi).sub
    contDiffAt_const)

lemma lead_c (h : Regular (K x) (height x)) (n : ℕ) :
    ContDiffAt ℝ (n+1:ℕ) lead x := by
  have hw := tiltWeight_c h n
  unfold lead coeff tilt
  fun_prop

lemma tiltWeight_pos (h : Regular (K x) (height x)) (hg : G x < K x) :
    0 < diff tiltWeight x := by
  have hd : HasDerivAt (slopeS (tilt x) (K x))
      (deriv (slopeS (tilt x) (K x)) (height x)) (height x) :=
    (lastD_eq (h.slopeS_smooth (tilt x) 0)).differentiableAt.hasDerivAt
  exact ((hd.const_mul (K x-G x)).sub_const 1).deriv.trans_gt
    (mul_pos (sub_pos.mpr hg) (h.slopeS_deriv (tilt x)))

lemma lead_diff (h : Regular (K x) (height x)) :
    diff lead x = tilt x * diff tiltWeight x :=
  (((diff_eq (x := x) (t := height x) (tiltWeight_c h 0)).const_mul (tilt x)).const_add
    (-coeff x)).deriv

lemma leading_eq (h : Regular (K x) (height x)) :
    leadingN (setting x) (height x) = mult x*lead x := by
  rw [Regular.leadingN_one (p := setting x) h rfl]
  change mult x*(-(coeff x+tilt x)-tilt x*(G x-K x)*slopeS (tilt x) (K x) (height x)) = _
  unfold lead tiltWeight
  ring

end Twin
end CrossZero.UpperArc
