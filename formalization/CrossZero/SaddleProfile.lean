module

public import CrossZero.UpperSigns

@[expose] public section

/-! Dividing the signed squared width at the saddle by the squared
affine factor from the triangle gives a monotone profile. This identity
does not lose accuracy as B approaches the second centre locus. -/
noncomputable section
open Set Filter Topology Real
namespace CrossZero.Power.Upper

def pole (S : Data) := S.U - 2
def defect (S : Data) := 2/pole S - S.d
def central (S : Data) := S.U/(S.U-1)
def side (S : Data) (r : ℝ) := 1-r/S.U
def radicand (S : Data) (r : ℝ) := 2*(V S S.U-V S r)/W S r
def diffSq (S : Data) (r : ℝ) := 2*(V S S.U-V S r) - pole S * (W S r * side S r^2)
def profile (S : Data) (r : ℝ) := pole S + diffSq S r / (W S r * side S r^2)
def beta (S : Data) (r : ℝ) := 2*r/S.U - S.d*side S r
def test (S : Data) (r t : ℝ) :=
  beta S r * diffSq S t + defect S * pole S * side S r * (W S t * side S t^2)

variable {S : Data} {M r t : ℝ}

lemma Saddle.pole_pos (h : Saddle S M) : 0 < pole S := by
  unfold pole
  linarith [h.low,h.high]

lemma Saddle.central_pos (h : Saddle S M) : 1 ≤ central S :=
  (one_le_div (show 0 < S.U-1 by linarith [h.low,h.high])).mpr (by linarith)

lemma Saddle.central_lt (h : Saddle S M) : central S < 2 :=
  (div_lt_iff₀ (show 0 < S.U-1 by linarith [h.low,h.high])).mpr (by linarith [h.low,h.high])

lemma Saddle.center_inside (h : Saddle S M) : central S ∈ Ioo 0 S.U :=
  ⟨zero_lt_one.trans_le h.central_pos,h.central_lt.trans (by linarith [h.low,h.high])⟩

lemma side_pos (h : Saddle S M) (hr : r < S.U) : 0 < side S r :=
  sub_pos.mpr ((div_lt_one h.pos).mpr hr)

lemma side_saddle (h : Saddle S M) : side S S.U = 0 := by rw [side,div_self h.pos.ne',sub_self]

lemma side_deriv (S : Data) (r : ℝ) : HasDerivAt (side S) (-(1/S.U)) r :=
  ((hasDerivAt_id' r).div_const S.U).const_sub 1

lemma weight_side_deriv (S : Data) (hr : 0 < r) :
    HasDerivAt (fun t => W S t * side S t^2) (-W S r * side S r * beta S r/r) r := by
  refine ((W_deriv S hr).mul ((side_deriv S r).pow 2)).congr_deriv ?_
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,beta,Pi.pow_apply]
  field_simp
  ring

lemma force_decompose (h : Saddle S M) (r : ℝ) :
    2 * force S r + pole S * side S r * beta S r = defect S * pole S * side S r^2 := by
  rw [h.force_eq,Melnikov.force_factor h.pos,defect,beta,pole,side]
  have hp : 0 < S.U - 2 := h.pole_pos
  have hu := h.pos
  field_simp
  ring

lemma diffSq_deriv (h : Saddle S M) (hr : 0 < r) :
    HasDerivAt (diffSq S) (defect S * pole S * W S r * side S r^2/r) r := by
  refine ((((V_deriv h.basic hr).const_sub (V S S.U)).const_mul 2).sub
    ((weight_side_deriv S hr).const_mul (pole S))).congr_deriv ?_
  field_simp
  linear_combination W S r * force_decompose h r

lemma diffSq_end (h : Saddle S M) : diffSq S S.U = 0 := by simp [diffSq,side_saddle h]

lemma profile_eq (h : Saddle S M) (hr : 0 < r) (hu : r < S.U) :
    profile S r = radicand S r / side S r^2 := by
  have hw := W_pos S hr
  have hf := side_pos h hu
  unfold profile radicand diffSq
  field_simp
  ring

lemma profile_le (h : Saddle S M) (hd : 0 < defect S) (hr : 0 < r) (hu : r ≤ S.U) :
    profile S r ≤ pole S := by
  have hm : StrictMonoOn (diffSq S) (Icc r S.U) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun _ hx => (diffSq_deriv h (hr.trans_le hx.1)).continuousAt.continuousWithinAt) ?_
    intro x hx
    rw [interior_Icc] at hx
    have hp := hr.trans hx.1
    rw [(diffSq_deriv h hp).deriv]
    have := h.pole_pos
    have := W_pos S hp
    have := side_pos h hx.2
    positivity
  unfold profile
  have he := hm.monotoneOn (left_mem_Icc.mpr hu) (right_mem_Icc.mpr hu) hu
  rw [diffSq_end h] at he
  exact add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg he
      (mul_nonneg (W_pos S hr).le (sq_nonneg _)))

lemma test_deriv (h : Saddle S M) (r : ℝ) (ht : 0 < t) :
    HasDerivAt (test S r)
      (defect S*pole S*W S t*side S t/t * (2*(r-t)/S.U)) t := by
  refine (((diffSq_deriv h ht).const_mul (beta S r)).add
    ((weight_side_deriv S ht).const_mul (defect S*pole S*side S r))).congr_deriv ?_
  unfold beta side
  have := h.pos
  field_simp
  ring

lemma test_nonneg (h : Saddle S M) (hd : 0 < defect S) (hr : 0 < r) (hu : r < S.U) :
    0 ≤ test S r r := by
  have hm : StrictAntiOn (test S r) (Icc r S.U) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun _ hx => (test_deriv h r (hr.trans_le hx.1)).continuousAt.continuousWithinAt) ?_
    intro x hx
    rw [interior_Icc] at hx
    have hp := hr.trans hx.1
    rw [(test_deriv h r hp).deriv]
    have := h.pole_pos
    have := W_pos S hp
    have := side_pos h hx.2
    exact mul_neg_of_pos_of_neg (by positivity)
      (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) (sub_neg.mpr hx.1)) h.pos)
  have he := hm.antitoneOn (left_mem_Icc.mpr hu.le) (right_mem_Icc.mpr hu.le) hu.le
  simpa [test,diffSq_end h,side_saddle h] using he

lemma profile_deriv (h : Saddle S M) (hr : 0 < r) (hu : r < S.U) :
    HasDerivAt (profile S) (test S r r/(W S r * side S r^3 * r)) r := by
  have hw := W_pos S hr
  have hf := side_pos h hu
  refine (((diffSq_deriv h hr).div (weight_side_deriv S hr) (by positivity)).const_add
    (pole S)).congr_deriv ?_
  unfold test
  field_simp
  ring

theorem profile_mono (h : Saddle S M) (hd : 0 < defect S) :
    MonotoneOn (profile S) (Ioo 0 S.U) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
    (fun _ hr => (profile_deriv h hr.1 hr.2).continuousAt.continuousWithinAt) ?_ ?_
  · intro r hr
    rw [interior_Ioo] at hr
    exact (profile_deriv h hr.1 hr.2).differentiableAt.differentiableWithinAt
  intro r hr
  rw [interior_Ioo] at hr
  rw [(profile_deriv h hr.1 hr.2).deriv]
  exact div_nonneg (test_nonneg h hd hr.1 hr.2)
    (mul_pos (mul_pos (W_pos S hr.1) (pow_pos (side_pos h hr.2) 3)) hr.1).le

end CrossZero.Power.Upper
