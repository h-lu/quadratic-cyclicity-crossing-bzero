module

public import CrossZero.CutBounded

@[expose] public section

/-! Polynomial comparisons at a cut preceding a further passage.
These hold without a sign restriction on the quadratic coefficient k. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.UpperArc
open Horizontal
variable {a k T T' b g t : ℝ} {ι : Type*} {F : Filter ι} {p : ι → Params}
    {h u u' L : ι → ℝ}

lemma double_stop {z : Settings} {r : ℝ} (ht : r < t)
    (h : ∀ y ≥ r, 0 ≤ quadratic z y) (he : quadratic z t = 0) :
    z.b = 2*t ∧ z.g = t^2 := by
  have hm : IsLocalMin (quadratic z) t := by
    filter_upwards [lt_mem_nhds ht] with y hy
    exact he.trans_le (h y (le_of_lt hy))
  have hd : HasDerivAt (quadratic z) (2*t-z.b) t := by
    have hi := hasDerivAt_id' t
    exact (((hi.pow 2).sub (hi.const_mul z.b)).add_const z.g).congr_deriv (by norm_num)
  have hb := sub_eq_zero.mp (hm.hasDerivAt_eq_zero hd)
  rw [quadratic,← hb] at he
  exact ⟨hb.symm,by linarith⟩

lemma Regular.left_negative (h : Regular k T) (ha : 0 ≤ a) (hb : 0 < b) (hg : 0 < g) :
    leadingN (bounded a k b g) T < 0 := by
  rw [h.leadingN_one (p := bounded a k b g) rfl]
  apply mul_neg_of_pos_of_neg (h.factorN_pos _)
  change -(b+a)-a*(g-k)*slopeS a k T < 0
  have hu := h.slopeS_pos a
  have hv : 0 < k+foot (-a) k T*foot a k T := product_pos _ _ h.E_pos
  have hw : k*slopeS a k T ≤ 1 := by
    have hj : 0 < gap a k (E k T) := gap_pos _ _ h.E_pos
    have hf : slopeS a k T*(k+foot (-a) k T*foot a k T) = 1-gap a k (E k T) :=
      div_mul_cancel₀ _ hv.ne'
    linarith [mul_pos hu (mul_pos (h.foot_pos (-a)) (h.foot_pos a))]
  linarith [mul_le_mul_of_nonneg_left hw ha,mul_nonneg ha (mul_pos hg hu).le]

lemma cut_poly {l r : ℝ} (hl : 0 < l) (hr : 0 < r) (hrt : r ≤ t) (ht : t^2 ≤ k)
    (hd : 0 < cubic (-a) k t) :
    0 < cubic (-a) k r*(l^2-(-2*t)*l+t^2) - cubic a k l*(r^2- -(-2*t)*r+t^2) := by
  have hp := hr.trans_le hrt
  have h₁ := mul_nonneg (sub_nonneg.mpr ht) (mul_nonneg (sub_nonneg.mpr hrt) (add_pos hp hl).le)
  have h₂ := mul_pos hd (add_pos (mul_pos hr hl) (pow_pos hp 2))
  apply pos_of_mul_pos_right _ hp.le
  have hh := mul_pos (add_pos hr hl) (add_pos_of_nonneg_of_pos h₁ h₂)
  unfold cubic at *
  convert hh using 1
  ring

lemma Regular.right_positive (h : Regular k T) (hrt : foot (-a) k T ≤ t) (ht : t^2 ≤ k) :
    0 < leadingN (bounded a k (-2*t) (t^2)) T := by
  have hr := h.foot_pos (-a)
  have hp := hr.trans_le hrt
  have he := (h.foot_spec (-a)).1.2 (1/t)
    ⟨(one_div_pos.mpr hp).le,one_div_le_one_div_of_le hr hrt⟩
  have hd : 0 < cubic (-a) k t := by
    unfold D at he
    field_simp at he
    unfold cubic
    linarith
  simp only [leadingN,leading,Settings.flip_m,Settings.flip_b,Settings.flip_g,
    show (bounded a k (-2*t) (t^2)).m = 1 from rfl,one_mul]
  exact div_pos (cut_poly (h.foot_pos a) hr hrt ht hd) h.2

end CrossZero.UpperArc
