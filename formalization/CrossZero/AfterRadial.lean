module

public import CrossZero.DoubleLanding

@[expose] public section

/-! Reciprocal terminal angle on the outgoing side of the double
point. At the entrance angle 1+a, the physical radial coordinate
is T a e when the limiting reciprocal terminal angle is e. -/
noncomputable section
open Set Filter Topology Real
open scoped ContDiff
namespace CrossZero.UpperArc.Double.After
open Horizontal Fiber Equator Pole
open Saddle hiding ref tip
variable {a c l t s u v r e U V κ : ℝ} {p : Settings} {x : Family} {z : Plane}
  {K : Set BasePoint} {n : ℕ} {b : Chart K n} {g : Sector c κ}

def endR (a : ℝ) := 1/(1+a)
def A (a t : ℝ) := a/(1-t)*exp (t/(1-t)-1/a)
def T (a t : ℝ) := t*A a t
def M (t : ℝ) := t*(1-t)^2

lemma end_pos (ha : 0 < a) : 0 < endR a := one_div_pos.mpr (by linarith)
lemma end_lt (ha : 0 < a) : endR a < 1 := (div_lt_iff₀ (by linarith : 0 < 1+a)).mpr (by linarith)
lemma end_eq (ha : 0 < a) : T a (endR a) = 1 := by
  have hp : 0 < 1+a := by linarith
  have hs : 1 - endR a = a/(1+a) := by unfold endR;field_simp;ring
  have hv : endR a / (1-endR a) = 1/a := by rw [hs,endR];field_simp
  rw [T,A,hv,sub_self,exp_zero,mul_one,hs,endR]
  field_simp
@[simp] lemma T_zero (a : ℝ) : T a 0 = 0 := zero_mul _

lemma A_pos (ha : 0 < a) (ht : t < 1) : 0 < A a t :=
  mul_pos (div_pos ha (sub_pos.mpr ht)) (exp_pos _)
lemma T_pos (ha : 0 < a) (ht : t ∈ Ioo (0:ℝ) 1) : 0 < T a t :=
  mul_pos ht.1 (A_pos ha ht.2)
lemma A_c (a : ℝ) (ht : t < 1) (n : ℕ) : ContDiffAt ℝ n (A a) t := by
  unfold A
  fun_prop (disch := exact (sub_pos.mpr ht).ne')
lemma T_c (a : ℝ) (ht : t < 1) (n : ℕ) : ContDiffAt ℝ n (T a) t :=
  contDiffAt_id.mul (A_c a ht n)
lemma A_d (a : ℝ) (ht : t < 1) :
    HasDerivAt (A a) (A a t * ((2-t)/(1-t)^2)) t := by
  have hi := hasDerivAt_id' t
  have hh := hi.const_sub 1
  have hn := (sub_pos.mpr ht).ne'
  refine (((hasDerivAt_const t a).div hh hn).mul (((hi.div hh hn).sub_const (1/a)).exp)).congr_deriv ?_
  simp only [A,Pi.div_apply]
  generalize exp (t/(1-t)-1/a) = z
  field_simp
  ring
lemma T_d (a : ℝ) (ht : t < 1) : HasDerivAt (T a) (A a t/(1-t)^2) t := by
  have hn := (sub_pos.mpr ht).ne'
  refine ((hasDerivAt_id' t).mul (A_d a ht)).congr_deriv ?_
  field_simp
  ring
lemma T_rate (a : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (T a) (T a t/M t) t := by
  refine (T_d a ht.2).congr_deriv ?_
  rw [T,M,mul_div_mul_left _ _ ht.1.ne']

lemma increasing (ha : 0 < a) : StrictMonoOn (T a) (Iio 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Iio _)
    (fun t ht => (T_d a ht).continuousAt.continuousWithinAt)
  intro t ht
  have h : t < 1 := interior_subset ht
  rw [(T_d a h).deriv]
  exact div_pos (A_pos ha h) (sq_pos_of_pos (sub_pos.mpr h))

lemma boundary (ha : 0 < a) (hU : U ∈ Ioo (0:ℝ) 1) :
    ∃ V ∈ Ioo 0 (endR a), T a V = U := by
  have h : Icc (0:ℝ) (endR a) ⊆ Iio 1 := fun _ ht => ht.2.trans_lt (end_lt ha)
  obtain ⟨V,hV,hv⟩ := intermediate_value_Icc (end_pos ha).le
    (show ContinuousOn (T a) (Icc 0 (endR a)) from
      fun _ ht => (T_d a (h ht)).continuousAt.continuousWithinAt)
    (show U ∈ Icc _ _ by rw [T_zero,end_eq ha];exact Ioo_subset_Icc_self hU)
  refine ⟨V,⟨hV.1.lt_of_ne ?_,hV.2.lt_of_ne ?_⟩,hv⟩
  · intro he;rw [← he,T_zero] at hv;exact hU.1.ne hv
  · intro he;rw [he,end_eq ha] at hv;exact hU.2.ne' hv

end CrossZero.UpperArc.Double.After
