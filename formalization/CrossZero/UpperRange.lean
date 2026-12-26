module

public import CrossZero.UpperIntegral

@[expose] public section

/-! Existence of the limiting foot. At infinity and at the first
nonpositive value of D the primitive exceeds every prescribed e.
Neither the degree nor the order of a possible root is fixed. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.UpperArc
open Horizontal
variable {a k s e R : ℝ}

lemma Clear.mono (h : Clear a k s) : StrictMonoOn (I a k) (Icc 0 s) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun x hx => (h.below hx).I_deriv.continuousAt.continuousWithinAt) ?_
  rw [interior_Icc]
  intro x hx
  have hi := h.below (Ioo_subset_Icc_self hx)
  rw [hi.I_deriv.deriv]
  exact div_pos hx.1 hi.pos

lemma Clear.I_nonneg (h : Clear a k s) : 0 ≤ I a k s := by
  simpa only [I_zero] using h.mono.monotoneOn (left_mem_Icc.mpr h.1)
    (right_mem_Icc.mpr h.1) h.1

def upperCoeff (a k : ℝ) := 1+|a|+|k|

lemma upperCoeff_pos (a k : ℝ) : 0 < upperCoeff a k := by unfold upperCoeff;positivity

lemma D_le (a k : ℝ) (hs : 1 ≤ s) : D a k s ≤ upperCoeff a k*s^2 := by
  have h : 0 ≤ s := zero_le_one.trans hs
  have h₁ : a*s ≤ |a| * s^2 := by
    exact (mul_le_mul_of_nonneg_right (le_abs_self _) h).trans
      (mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg _))
  unfold D upperCoeff
  nlinarith [mul_le_mul_of_nonneg_right (le_abs_self k) (sq_nonneg s)]

lemma Clear.at_infinity (h : Clear a k s) (hs : 1 ≤ s) :
    Real.log s ≤ upperCoeff a k*I a k s := by
  let f (t) := upperCoeff a k*I a k t-Real.log t
  have hh : MonotoneOn f (Icc 1 s) := by
    apply closed_monotone
    intro t ht
    have hp := zero_lt_one.trans_le ht.1
    have hi := h.below ⟨hp.le,ht.2⟩
    refine ⟨_,(hi.I_deriv.const_mul _).sub ((hasDerivAt_id' _).log hp.ne'),sub_nonneg.mpr ?_⟩
    rw [time,← mul_div_assoc,div_le_div_iff₀ hp hi.pos]
    nlinarith [D_le a k ht.1]
  have ht := hh (left_mem_Icc.mpr hs) (right_mem_Icc.mpr hs) hs
  simp only [f,Real.log_one] at ht
  linarith [mul_nonneg (upperCoeff_pos a k).le (h.below ⟨zero_le_one,hs⟩).I_nonneg]

lemma first_stop (hR : 0 ≤ R) (h : ¬ Clear a k R) :
    ∃ x ∈ Ioc (0:ℝ) R, D a k x ≤ 0 ∧ ∀ s ∈ Ico (0:ℝ) x, Clear a k s := by
  have hh : (Icc (0:ℝ) R ∩ {x | D a k x ≤ 0}).Nonempty := by
    by_contra hn
    exact h ⟨hR,fun x hx => lt_of_not_ge fun he => hn ⟨x,hx,he⟩⟩
  obtain ⟨x,hx,hi⟩ := (isCompact_Icc.inter_right
    (isClosed_le (D_c a k) continuous_const)).exists_isLeast hh
  have hd : D a k x ≤ 0 := hx.2
  have hp : 0 < x := hx.1.1.lt_of_ne (by intro h0;rw [← h0,D_zero] at hd;linarith)
  refine ⟨x,⟨hp,hx.1.2⟩,hd,fun s hs => ⟨hs.1,fun u hu => ?_⟩⟩
  have ht := hu.2.trans_lt hs.2
  exact lt_of_not_ge (fun he => ht.not_ge (hi ⟨⟨hu.1,ht.le.trans hx.1.2⟩,he⟩))

def stopCoeff (a k x : ℝ) := 1+|a|+2*|k| * x

lemma stopCoeff_pos (a k : ℝ) (hx : 0 < s) : 0 < stopCoeff a k s := by
  unfold stopCoeff;positivity

lemma D_stop {x : ℝ} (hd : D a k x ≤ 0) (hs : s ∈ Ico (0:ℝ) x) :
    D a k s ≤ stopCoeff a k x*(x-s) := by
  have ht : 0 ≤ x := hs.1.trans hs.2.le
  have hle : -a-k*(x+s) ≤ stopCoeff a k x := by
    unfold stopCoeff
    nlinarith [neg_le_abs a,mul_le_mul_of_nonneg_right (neg_le_abs k) (add_nonneg ht hs.1),
      mul_le_mul_of_nonneg_left hs.2.le (abs_nonneg k)]
  unfold D at hd ⊢
  nlinarith [mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr hs.2.le)]

end CrossZero.UpperArc
