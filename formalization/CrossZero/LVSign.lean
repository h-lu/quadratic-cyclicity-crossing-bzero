module

public import CrossZero.LVBarrier

@[expose] public section

/-! Uniform control of the drift correction, also near the upper affine
barrier. These estimates concern the whole periodic trajectory. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.Params.LV
variable {p : Params} {v u H : ℝ} {z : Plane}

lemma cap_estimate (hf : flat p v) (hδ : p.δ ≠ 0)
    (hu : 4 ≤ u) (hm : u ≤ H)
    (h : v < 0 → -v * |p.δ| ≤ U v H * H) :
    4*p.δ^2 < U v u * u^2 := by
  have hd := abs_pos.mpr hδ
  have hd' := hf.2.2.2
  have hp : 0 < u := by linarith
  have hH := hp.trans_le hm
  have hdd : 4*p.δ^2 < |p.δ|/4 := by nlinarith [sq_abs p.δ]
  by_cases ha : 1/2 ≤ U v u
  · exact hdd.trans (by nlinarith [mul_le_mul_of_nonneg_right ha (sq_nonneg u)])
  have hv : v < 0 := neg_of_mul_neg_left
    (show v*u < 0 by unfold U at ha; linarith) hp.le
  have h₁ := h hv
  have h₂ : 0 < U v H := pos_of_mul_pos_left
    ((mul_pos (neg_pos.mpr hv) hd).trans_le h₁) hH.le
  have h₃ : U v H ≤ U v u := by unfold U; nlinarith
  have h₄ : H ≤ 2*u := by
    apply le_of_mul_le_mul_left _ (neg_pos.mpr hv)
    unfold U at h₂ ha
    linarith
  have h₅ := mul_le_mul h₃ h₄ hH.le (h₂.le.trans h₃)
  have h₆ := mul_le_mul_of_nonneg_right (h₁.trans h₅) hp.le
  have h₇ := mul_le_mul_of_nonneg_right (show 1/2 ≤ -v*u by unfold U at ha; linarith) hd.le
  exact hdd.trans_le (by linarith)

lemma square_coeff (h : locus p v) (hf : flat p v) :
    0 ≤ p.B + s v * (1+p.B) := by
  have hc := C_pos hf
  by_cases hv : v < 0
  · have hb : 2*v ≤ p.B := by
      apply le_of_mul_le_mul_right _ hc
      unfold C
      rw [h.2.1]
      nlinarith [(abs_le.mp hf.1).1]
    rw [s,max_eq_left (by linarith : 0 ≤ -4*v)]
    nlinarith [(abs_le.mp hf.2.1).1]
  rw [s,max_eq_right (by linarith : -4*v ≤ 0),zero_mul,add_zero]
  apply nonneg_of_mul_nonneg_left _ hc
  exact h.2.1.symm ▸ not_lt.mp hv

lemma leading (hf : flat p v) (hu : 0 ≤ u) : 1/2 ≤ 1+3*v*u - s v*A v u := by
  unfold s A
  rcases le_total v 0 with hv|hv
  · rw [max_eq_left (by linarith : 0 ≤ -4*v)]
    have h : 0 ≤ -v*(1+4*v) := mul_nonneg (by linarith) (by linarith [(abs_le.mp hf.1).1])
    linarith [mul_nonneg h hu,(abs_le.mp hf.1).1]
  rw [max_eq_right (by linarith : -4*v ≤ 0)]
  linarith [mul_nonneg hv hu]

lemma high_quad (hf : flat p v) (hu : 4 ≤ u) :
    C v*(p.b*u)^2/2 ≤ -(p.b^2*A v u*lin p v u) := by
  have h₁ := C_pos hf
  have hu' : 0 ≤ u := by linarith
  have h₂ : u/2 ≤ - A v u := by
    unfold A
    nlinarith [(abs_le.mp hf.1).1]
  have h₃ : C v*u ≤ lin p v u := le_add_of_nonneg_right (D_pos hf).le
  have h₄ := mul_le_mul h₂ h₃ (mul_nonneg h₁.le hu') (by linarith)
  linarith [mul_le_mul_of_nonneg_left h₄ (sq_nonneg p.b)]

lemma high_pos (h : locus p v) (hf : flat p v)
    (hu : 4 ≤ q z) (hcap : 4*p.δ^2 < U v (q z) * (q z)^2) :
    0 < residual p v z := by
  have hu' : 0 < q z := by linarith
  have hU := pos_of_mul_pos_left ((by positivity : 0 ≤ 4*p.δ^2).trans_lt hcap)
    (sq_nonneg (q z))
  have hl := mul_le_mul_of_nonneg_left (leading hf hu'.le) hU.le
  have hb := high_quad hf hu
  have hx := mul_nonneg (square_coeff h hf) (sq_nonneg z.1)
  have he : - C v * p.δ^2/2 ≤ (C v*(p.b*q z)^2/2 + C v*p.b*p.δ) * (q z)^2 := by
    linarith [mul_nonneg (C_pos hf).le (sq_nonneg (p.b*(q z)^2+p.δ))]
  have hc : C v ≤ 4 := by unfold C; linarith [(abs_le.mp hf.1).2]
  have hg : 0 < U v (q z)/2 + (C v*(p.b*q z)^2/2 + C v*p.b*p.δ) := by
    apply pos_of_mul_pos_left _ (sq_nonneg (q z))
    linarith [mul_le_mul_of_nonneg_right hc (sq_nonneg p.δ)]
  unfold residual
  linarith

lemma low_pos (h : locus p v) (hf : flat p v) (hu : q z ∈ Icc 0 4) :
    0 < residual p v z := by
  have h₁ := C_pos hf
  have h₂ : C v ≤ 2 := by unfold C; linarith [(abs_le.mp hf.1).2]
  have h₃ : D p ≤ 2 := by
    apply le_of_mul_le_mul_left _ (show 0 < 1+2*p.B by linarith [(abs_le.mp hf.2.1).1])
    rw [D_mul hf]
    linarith [(abs_le.mp hf.2.1).1]
  have h₄ : U v (q z) ≥ 1/2 := by unfold U; nlinarith [(abs_le.mp hf.1).1,hu.1,hu.2]
  have hl := mul_le_mul h₄ (leading hf hu.1) (by norm_num) (by linarith)
  have hx := mul_nonneg (square_coeff h hf) (sq_nonneg z.1)
  have han : A v (q z) ≤ 1 := by
    unfold A
    linarith [mul_nonneg (show 0 ≤ 1+v by linarith [(abs_le.mp hf.1).1]) hu.1]
  have hlin : 0 ≤ lin p v (q z) := add_nonneg (mul_nonneg h₁.le hu.1) (D_pos hf).le
  have hlin' : lin p v (q z) ≤ 10 := by
    unfold lin
    linarith [mul_le_mul h₂ hu.2 hu.1 (by norm_num)]
  have hb : p.b^2 ≤ (1/16)^2 := by nlinarith [hf.2.2.1,sq_abs p.b,abs_nonneg p.b]
  have ha : p.b^2*A v (q z)*lin p v (q z) ≤ (1/16)^2*10 := by
    exact mul_le_mul ((mul_le_of_le_one_right (sq_nonneg _) han).trans hb) hlin' hlin (by norm_num)
  have hd : |C v*p.b*p.δ| ≤ 2*(1/16)*(1/64) := by
    rw [abs_mul,abs_mul,abs_of_pos h₁]
    exact mul_le_mul (mul_le_mul h₂ hf.2.2.1 (abs_nonneg _) (by norm_num))
      hf.2.2.2 (abs_nonneg _) (by norm_num)
  unfold residual
  linarith [(abs_le.mp hd).1]

end CrossZero.Params.LV
