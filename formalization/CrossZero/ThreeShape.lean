module

public import CrossZero.ThreeGrowth

@[expose] public section

/-! Sign rules for mixed endpoint signs. The case of a negative
right endpoint uses the actual positive denominator at the turn. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Peak.Three
open Saddle
variable {ι : Type*} {F : Filter ι} {J P Q K u v r b : ℝ}
  {p q k s : ι → ℝ} {A B C : ι → ℝ → ℝ}

variable {x y L R a c d h σ : ℝ}

lemma negative (hx : 0 < x) (hy : 0 < y) (ha : 0 < a) (hc : 0 < c)
    (hd : 0 < d) (hL : L ≤ 0) (hR : 0 ≤ R) (hn : L ≠ 0 ∨ R ≠ 0) :
    x*L*a-y*R+d*R*L*c < 0 := by
  apply add_neg_of_neg_of_nonpos
  · apply sub_neg.mpr
    rcases hn with hn|hn
    · exact (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hx (lt_of_le_of_ne hL hn)) ha).trans_le
        (mul_nonneg hy.le hR)
    · exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hx.le hL) ha.le)
        (mul_pos hy (lt_of_le_of_ne hR hn.symm))
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg hd.le hR) hL) hc.le

lemma positive (hx : 0 < x) (hy : 0 < y) (hc : 0 < c) (hd : 0 < d)
    (hL : 0 ≤ L) (hR : R ≤ 0) (hn : L ≠ 0 ∨ R ≠ 0)
    (ha : 0 < a-d*h*c) (hp : 0 < R+x*h) :
    0 < x*L*a-y*R+d*R*L*c := by
  have he : 0 < x*a + d*R*c := by
    have h₁ := mul_pos hx ha
    have h₂ := mul_pos (mul_pos hd hp) hc
    linarith
  rw [show x*L*a-y*R+d*R*L*c = L*(x*a+d*R*c)-y*R by ring]
  apply sub_pos.mpr
  rcases hn with hn|hn
  · exact (mul_nonpos_of_nonneg_of_nonpos hy.le hR).trans_lt (mul_pos (lt_of_le_of_ne hL hn.symm) he)
  exact lt_of_lt_of_le (mul_neg_of_pos_of_neg hy (lt_of_le_of_ne hR hn)) (mul_nonneg hL he.le)

lemma derivative (hJ : 0 < J) (hs : 0 < σ) (ht : 0 < x)
    {U V : ℝ → ℝ} (ha : HasDerivAt U (deriv U x) x) (hc : HasDerivAt V (deriv V x) x)
    (hl : 0 < lower J Q V x) (P d L R : ℝ) :
    ∃ e > 0, HasDerivAt (form J P Q σ d L R U V)
      (e*L*(turnTest J P Q σ U V x-d*R)) x := by
  have hy := power_pos J Q ht
  refine ⟨σ*J/(x*power J Q x)*lower J Q V x,mul_pos
    (div_pos (mul_pos hs hJ) (mul_pos ht hy)) hl,?_⟩
  apply (form_deriv hJ hs ht ha hc P Q d L R).congr_deriv
  rw [turnTest,test,quotient]
  field_simp

end CrossZero.UpperArc.Peak.Three
