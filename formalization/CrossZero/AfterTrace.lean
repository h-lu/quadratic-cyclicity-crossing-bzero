module

public import CrossZero.AfterFlight

@[expose] public section

/-! The limiting trajectory in the original scaled plane, with
the reciprocal angle as coordinate. Its encoded form remains
regular also when the reciprocal terminal angle is zero. -/
noncomputable section
open Set Filter Topology Real
open scoped ContDiff
namespace CrossZero.UpperArc.Double.After
open Horizontal Fiber Equator Pole
open Saddle hiding ref tip
variable {a c l t s u v r e U V κ : ℝ} {p : Settings} {x : Family} {z : Plane}
  {K : Set BasePoint} {n : ℕ} {b : Chart K n} {g : Sector c κ}

def curve (a e t : ℝ) : Plane := (-A a t/T a e,(T a t-T a e)/T a e)
def footR (a e t : ℝ) := T a e/A a t
def rise (a e t : ℝ) := (T a t-T a e)/A a t*(1+footR a e t)
def image (c a e t : ℝ) : Horizontal.State := (c,atFoot (baseP,footR a e t),rise a e t)

lemma footR_eq (ha : 0 < a) (he : e < 1) : footR a e e = e :=
  mul_div_cancel_right₀ _ (A_pos ha he).ne'

lemma image_end (c : ℝ) (ha : 0 < a) (he : e < 1) :
    image c a e e = (c,atFoot (baseP,e),0) := by
  simp only [image,rise,footR_eq ha he,sub_self,zero_div,zero_mul]

lemma footR_c (a e : ℝ) (ht : t < 1) (ha : 0 < a) (n : ℕ) :
    ContDiffAt ℝ n (footR a e) t := contDiffAt_const.div (A_c a ht n) (A_pos ha ht).ne'

lemma image_c (c : ℝ) (ha : 0 < a) (he : e ∈ Ico (0:ℝ) 1) (n : ℕ) :
    ContDiffAt ℝ n (fun y : Plane => image c a y.1 y.2) (e,e) := by
  have hd := (T_c a he.2 n).comp (e,e) (f := @Prod.fst ℝ ℝ) contDiffAt_fst
  have ht := (T_c a he.2 n).comp (e,e) (f := @Prod.snd ℝ ℝ) contDiffAt_snd
  have hs := (A_c a he.2 n).comp (e,e) (f := @Prod.snd ℝ ℝ) contDiffAt_snd
  have hv := (A_pos ha he.2).ne'
  have hr : ContDiffAt ℝ n (fun y : Plane => footR a y.1 y.2) (e,e) := hd.div hs hv
  have hf : ContDiffAt ℝ n atFoot (baseP,footR a e e) := foot_c
    (by rw [footR_eq ha he.2];linarith [he.1])
  exact contDiffAt_const.prodMk ((hf.comp (e,e) (f := fun y : Plane => (baseP,footR a y.1 y.2))
    (contDiffAt_const.prodMk hr)).prodMk (((ht.sub hd).div hs hv).mul (contDiffAt_const.add hr)))

lemma curve_left (ha : 0 < a) (he : e ∈ Ioo (0:ℝ) 1) (ht : t < 1) :
    (curve a e t).1 < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos (A_pos ha ht)) (T_pos ha he)

lemma curve_d (ha : 0 < a) (he : e ∈ Ioo (0:ℝ) 1) (ht : t < 1) :
    HasDerivAt (curve a e) ((-1/(1-t)^2) • linear (-2) 1 (curve a e t)) t := by
  have hp := T_pos ha he
  have hv := sub_pos.mpr ht
  refine (((A_d a ht).neg.div_const (T a e)).prodMk
    (((T_d a ht).sub_const (T a e)).div_const (T a e))).congr_deriv ?_
  simp only [linear,curve,Prod.ext_iff,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  constructor
  · rw [show T a t = t*A a t from rfl]
    field_simp
    ring
  field_simp

lemma curve_ratio (ha : 0 < a) (he : e ∈ Ioo (0:ℝ) 1) (ht : t < 1) :
    UpperArc.ratio (curve a e t) = footR a e t := by
  have hs := T_pos ha he
  have hp := A_pos ha ht
  rw [UpperArc.ratio,curve,footR]
  field_simp

lemma curve_encode (c : ℝ) (ha : 0 < a) (he : e ∈ Ioo (0:ℝ) 1) (ht : t < 1) :
    encode c baseP (curve a e t) = image c a e t := by
  rw [UpperArc.encode,verticalScale,curve_ratio ha he ht,image,rise]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  have hs := T_pos ha he
  change (T a t-T a e)/T a e * (T a e/A a t)*(1+footR a e t) = _
  rw [← mul_div_assoc,div_mul_cancel₀ _ hs.ne']

end CrossZero.UpperArc.Double.After
