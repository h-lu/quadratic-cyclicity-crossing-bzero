module

public import CrossZero.Balance

@[expose] public section

/-! Quantitative exclusion of small-height periodic orbits.
The bound is independent of the diameter in the x direction. -/

noncomputable section
open Set Filter Topology
namespace CrossZero

variable {B k α b δ : ℝ} {Γ : Orbit}

/-- The small box used only for the preliminary geometric estimates. -/
def small (B k α b δ : ℝ) : Prop :=
  |B| ≤ 1/16 ∧ |k| ≤ 1/16 ∧ |α| ≤ 1/16 ∧ |b| ≤ 1/16 ∧ |δ| ≤ 1/16

lemma small_of_norm (h : Real.sqrt (B^2 + k^2 + α^2 + b^2 + δ^2) < 1/16) :
    small B k α b δ := by
  have hs := (Real.sqrt_lt' (by norm_num : (0:ℝ) < 1/16)).mp h
  have aux (x : ℝ) (hx : x^2 ≤ B^2 + k^2 + α^2 + b^2 + δ^2) : |x| ≤ 1/16 :=
    (sq_le_sq₀ (abs_nonneg x) (by norm_num)).mp (by rw [sq_abs]; exact hx.trans hs.le)
  exact ⟨aux B (by nlinarith [sq_nonneg k,sq_nonneg α,sq_nonneg b,sq_nonneg δ]),
    aux k (by nlinarith [sq_nonneg B,sq_nonneg α,sq_nonneg b,sq_nonneg δ]),
    aux α (by nlinarith [sq_nonneg B,sq_nonneg k,sq_nonneg b,sq_nonneg δ]),
    aux b (by nlinarith [sq_nonneg B,sq_nonneg k,sq_nonneg α,sq_nonneg δ]),
    aux δ (by nlinarith [sq_nonneg B,sq_nonneg k,sq_nonneg α,sq_nonneg b])⟩

lemma damping_part_bound (hs : small B k α b δ) {u : ℝ} (hu : |u| ≤ 1) :
    |b + α*u| ≤ 1/8 := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have h := mul_le_mul hs.2.2.1 hu (abs_nonneg _) (by norm_num)
  linarith [hs.2.2.2.1]

lemma horizontal_pos (hs : small B k α b δ) {z : Plane}
    (hx : |z.1| ≤ 1) (hq : |q z| ≤ 1/4) :
    0 < ((Y B k α b δ).eval z).1 := by
  have hx2 : z.1^2 ≤ 1 := by nlinarith [(sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr hx, sq_abs z.1]
  have hq2 : q z^2 ≤ 1 := by
    have := (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mpr hq
    rw [sq_abs] at this
    linarith
  have hb : |(b + α*q z)*z.1| ≤ 1/8 := by
    rw [abs_mul]
    exact (mul_le_mul (damping_part_bound hs (by linarith : |q z| ≤ 1)) hx
      (abs_nonneg _) (by norm_num)).trans (by norm_num)
  rw [Y_eval]
  dsimp only
  have h1 := mul_le_mul (abs_le.mp hs.2.1).2 hq2 (sq_nonneg _) (by norm_num)
  have h2 := mul_le_mul_of_nonneg_right (abs_le.mp hs.1).1 (sq_nonneg z.1)
  linarith [(abs_le.mp hq).2, (abs_le.mp hb).1]

/-- A necessary condition on the drift at a zero of the damping. -/
theorem drift_le_of_damping_zero (hs : small B k α b δ) {u : ℝ}
    (hu : |u| ≤ 1) (hn : u ≠ 0) (hz : damping B α b δ u = 0) : |δ| ≤ |u| := by
  have hB : 1/2 ≤ |1 + 2*B| :=
    le_trans (by linarith [(abs_le.mp hs.1).1]) (le_abs_self _)
  have he : (1 + 2*B)*δ = (b + α*u)*u := by
    unfold damping at hz
    exact (div_eq_iff hn).mp (sub_eq_zero.mp hz).symm
  have ht := congrArg abs he
  rw [abs_mul, abs_mul] at ht
  have h1 := mul_le_mul_of_nonneg_right hB (abs_nonneg δ)
  have h2 := mul_le_mul_of_nonneg_right (damping_part_bound hs hu) (abs_nonneg u)
  linarith [abs_nonneg u]

/-- For every periodic orbit, even one which is not isolated, the
largest absolute height exceeds 1/4. -/
theorem high_abs_turn (hs : small B k α b δ) (hΓ : IsPeriodicOrbit (Y B k α b δ) Γ) :
    ∃ z ∈ Γ, (∀ w ∈ Γ, |q w| ≤ |q z|) ∧ 1/4 < |q z| ∧ |z.1| ≤ 1 := by
  obtain ⟨z,hz,hmax⟩ := (periodicOrbit_isCompact hΓ).exists_isMaxOn hΓ.nonempty
    continuous_q.abs.continuousOn
  have hm (w) (hw : w ∈ Γ) : |q w| ≤ |q z| := hmax hw
  obtain ⟨ht,hneg⟩ := regular_abs_turn hΓ hz hm
  have he : |z.1| * |q z| = |δ| := by
    rw [← abs_mul,eq_neg_of_add_eq_zero_left ht,abs_neg]
  have aux (hδ : |δ| ≤ |q z|) : |z.1| ≤ 1 :=
    (mul_le_mul_iff_left₀ (abs_pos.mpr (q_ne_zero hΓ hz))).mp (by rwa [he,one_mul])
  have hq : 1/4 < |q z| := by
    by_contra! hsmall
    obtain ⟨w,hw,hzero⟩ := damping_zero hΓ
    have hwq := hm w hw
    have hd := drift_le_of_damping_zero hs (by linarith : |q w| ≤ 1) (q_ne_zero hΓ hw) hzero
    exact (horizontal_pos hs (aux (hd.trans hwq)) hsmall).not_ge hneg.le
  exact ⟨z,hz,hm,hq,aux (by linarith [hs.2.2.2.2])⟩

end CrossZero
