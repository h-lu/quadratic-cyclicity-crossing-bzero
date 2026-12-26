module

public import CrossZero.OrdinaryExpansion

@[expose] public section

/-! A strict determinant controls orientation in the presence of
two absolute errors, each relative to the sum of the two defects. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.UpperArc
variable {u v j s A B N δ ε η D : ℝ}

lemma against_sign (hu : u < 0) (h : 0 ≤ B*N) :
    D*|B| ≤ |D*B-u*N| := by
  rcases lt_trichotomy B 0 with hb|rfl|hb
  · have hn := nonpos_of_mul_nonneg_right h hb
    rw [abs_of_neg hb]
    exact le_trans (by linarith [mul_nonneg_of_nonpos_of_nonpos hu.le hn] :
      D*(-B) ≤ -(D*B-u*N)) (neg_le_abs _)
  · simp; positivity
  · have hn := nonneg_of_mul_nonneg_right h hb
    rw [abs_of_pos hb]
    exact le_trans (by linarith [mul_nonpos_of_nonpos_of_nonneg hu.le hn] :
      D*B ≤ D*B-u*N) (le_abs_self _)

lemma orient_det (hu : u < 0) (hd : 0 < u*s-v*j) (hm : 0 < |A|+|B|)
    (hc : (|u|+|v|)*(|j| *ε+|u| *η) < (u*s-v*j)*(|u|-ε))
    (h₁ : |A*u+B*v| ≤ ε*(|A|+|B|)) (h₂ : |N-(A*j+B*s)| ≤ η*(|A|+|B|)) :
    B*N < 0 := by
  let m := |A|+|B|
  have hl : (|u|-ε)*m ≤ (|u|+|v|)*|B| := by
    have hh := abs_sub (A*u+B*v) (B*v)
    rw [add_sub_cancel_right,abs_mul,abs_mul] at hh
    unfold m
    linarith
  by_contra! h
  have hh : (u*s-v*j)*|B| ≤ (|j| *ε+|u| *η)*m := by
    refine (against_sign hu h).trans ?_
    rw [show (u*s-v*j)*B-u*N = -j*(A*u+B*v)-u*(N-(A*j+B*s)) by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_neg,abs_mul,add_mul,mul_assoc,mul_assoc |u|]
    exact add_le_add (mul_le_mul_of_nonneg_left h₁ (abs_nonneg _))
      (mul_le_mul_of_nonneg_left h₂ (abs_nonneg _))
  have ha := mul_le_mul_of_nonneg_left hl hd.le
  have hb := mul_le_mul_of_nonneg_left hh (add_nonneg (abs_nonneg u) (abs_nonneg v))
  have hr := mul_lt_mul_of_pos_right hc hm
  change (|u|+|v|)*(|j| *ε+|u| *η)*m < (u*s-v*j)*(|u|-ε)*m at hr
  linarith

lemma error_value {W C h : ℝ} (hh : |δ| ≤ h*(|A|+|B|))
    (he : |A*u+B*v+δ*W| ≤ C*|δ|) (hc : 0 < C) :
    |A*u+B*v| ≤ ((C+|W|)*h)*(|A|+|B|) := by
  have ht := abs_sub (A*u+B*v+δ*W) (δ*W)
  rw [add_sub_cancel_right,abs_mul] at ht
  have hv := mul_le_mul_of_nonneg_left hh (add_nonneg hc.le (abs_nonneg W))
  linarith

lemma error_num {W h : ℝ} (hh : |δ| ≤ h*(|A|+|B|)) (he : N = A*j+B*s+δ*W) :
    |N-(A*j+B*s)| ≤ (|W| *h)*(|A|+|B|) := by
  rw [he,add_sub_cancel_left,abs_mul,mul_comm |δ|,mul_assoc]
  exact mul_le_mul_of_nonneg_left hh (abs_nonneg _)

end CrossZero.UpperArc
