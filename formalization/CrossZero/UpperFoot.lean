module

public import CrossZero.UpperRange

@[expose] public section

/-! The first-integral equation has a unique solution in the
component of the origin. The reciprocal of that solution is
the limiting foot of a regular turn. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.UpperArc
open Horizontal
variable {a k x s t e T : ℝ}

lemma Clear.at_stop (h : Clear a k s) (hs : s ∈ Ico (x/2) x)
    (hd : D a k x ≤ 0) (hx : 0 < x) :
    x/2*(Real.log (x/2)-Real.log (x-s)) ≤ stopCoeff a k x*I a k s := by
  let C := stopCoeff a k x
  let f (t) := C*I a k t+x/2*Real.log (x-t)
  have hC : 0 < C := stopCoeff_pos _ _ hx
  have h₀ : 0 < x/2 := half_pos hx
  have hh : MonotoneOn f (Icc (x/2) s) := by
    apply closed_monotone
    intro t ht
    have ht' := ht.2.trans_lt hs.2
    have hg := sub_pos.mpr ht'
    have hi := h.below ⟨h₀.le.trans ht.1,ht.2⟩
    have hd' := (((hasDerivAt_id' t).const_sub x).log hg.ne').const_mul (x/2)
    refine ⟨_,(hi.I_deriv.const_mul C).add hd',?_⟩
    have hq : x/2*D a k t ≤ C*t*(x-t) := by
      have hv := mul_le_mul_of_nonneg_left (D_stop hd ⟨h₀.le.trans ht.1,ht'⟩) h₀.le
      have hr := mul_le_mul_of_nonneg_right ht.1 (mul_pos hC hg).le
      dsimp only [C] at hr ⊢
      linarith
    rw [time,neg_div,one_div,mul_neg,← div_eq_mul_inv,← mul_div_assoc,← sub_eq_add_neg,
      sub_nonneg,div_le_div_iff₀ hg hi.pos]
    exact hq
  have ht := hh (left_mem_Icc.mpr hs.1) (right_mem_Icc.mpr hs.1) hs.1
  dsimp only [f,C] at ht
  rw [show x-x/2=x/2 by ring] at ht
  linarith [mul_nonneg (stopCoeff_pos a k hx).le
    (h.below ⟨h₀.le,hs.1⟩).I_nonneg]

theorem exceeds (a k : ℝ) (he : 0 < e) : ∃ s, Clear a k s ∧ e ≤ I a k s := by
  let R := Real.exp (upperCoeff a k*e)
  have hc := upperCoeff_pos a k
  have hR : 1 ≤ R := Real.one_le_exp (mul_pos hc he).le
  by_cases h : Clear a k R
  · have hh := h.at_infinity hR
    dsimp only [R] at hh
    rw [Real.log_exp] at hh
    exact ⟨R,h,le_of_mul_le_mul_left hh hc⟩
  obtain ⟨x,hx,hd,hg⟩ := first_stop (zero_le_one.trans hR) h
  have h₀ := half_pos hx.1
  let C := stopCoeff a k x
  have hC : 0 < C := stopCoeff_pos a k hx.1
  let δ := Real.exp (Real.log (x/2)-C*e/(x/2))
  have hd' : 0 < δ := Real.exp_pos _
  have hh : δ < x/2 := (Real.exp_lt_exp.mpr
    (sub_lt_self (Real.log (x/2)) (div_pos (mul_pos hC he) h₀))).trans_eq (Real.exp_log h₀)
  have hs : x-δ ∈ Ico (x/2) x := ⟨by linarith,sub_lt_self _ hd'⟩
  have hu := hg (x-δ) ⟨h₀.le.trans hs.1,hs.2⟩
  have hi := hu.at_stop hs hd hx.1
  rw [sub_sub_cancel,show Real.log δ = _ from Real.log_exp _,sub_sub_cancel,
    mul_div_cancel₀ _ h₀.ne'] at hi
  exact ⟨x-δ,hu,le_of_mul_le_mul_left hi hC⟩

lemma I_injective (hs : Clear a k s) (ht : Clear a k t) (h : I a k s = I a k t) : s = t := by
  rcases le_total s t with hst|hts
  · exact ht.mono.injOn ⟨hs.1,hst⟩ (right_mem_Icc.mpr ht.1) h
  · exact hs.mono.injOn (right_mem_Icc.mpr hs.1) ⟨ht.1,hts⟩ h

theorem solve_I (a k : ℝ) (he : 0 < e) : ∃! s, Clear a k s ∧ I a k s = e := by
  obtain ⟨t,ht,hi⟩ := exceeds a k he
  have hc : ContinuousOn (I a k) (Icc 0 t) :=
    fun u hu => (ht.below hu).I_deriv.continuousAt.continuousWithinAt
  obtain ⟨s,hs,h⟩ := intermediate_value_Icc ht.1 hc (show e ∈ Icc (I a k 0) (I a k t) from
    ⟨by simpa only [I_zero] using he.le,hi⟩)
  exact ⟨s,⟨ht.below hs,h⟩,fun u hu => I_injective hu.1 (ht.below hs) (hu.2.trans h.symm)⟩

open Classical in
def root (a k e : ℝ) := if h : 0 < e then (solve_I a k h).exists.choose else 0

def foot (a k T : ℝ) := 1/root a k (E k T)

lemma root_spec (a k : ℝ) (he : 0 < e) :
    Clear a k (root a k e) ∧ I a k (root a k e) = e := by
  rw [root,dite_eq_left he]
  exact (solve_I a k he).exists.choose_spec

lemma root_pos (a k : ℝ) (he : 0 < e) : 0 < root a k e := by
  obtain ⟨h,hh⟩ := root_spec a k he
  exact h.1.lt_of_ne (by intro hz;rw [← hz,I_zero] at hh;linarith)

lemma Regular.foot_pos (h : Regular k T) (a : ℝ) : 0 < foot a k T :=
  one_div_pos.mpr (root_pos a k h.E_pos)

lemma Regular.foot_spec (h : Regular k T) (a : ℝ) :
    Clear a k (1/foot a k T) ∧ I a k (1/foot a k T) = E k T := by
  rw [foot,one_div_one_div]
  exact root_spec _ _ h.E_pos

end CrossZero.UpperArc
