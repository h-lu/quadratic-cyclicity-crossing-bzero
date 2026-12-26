module

public import CrossZero.TriangleCancel

@[expose] public section

/-! Uniform estimates at fixed U. In particular the small lower cutoff
used in defining the integrals does not appear in the bounds. -/
noncomputable section
open Set Filter Topology Real MeasureTheory
namespace CrossZero.Power.Upper.Triangle

variable {S : Data} {M Q r t L R K D : ℝ}

lemma Z_le_two (h : Window S M) (hr : 0 < r) (hu : r ≤ S.U) : Z S r ≤ 2 := by
  obtain ⟨hp,hq⟩ := side_mem h hr hu
  nlinarith [Z_upper h hr hu,h.below]

lemma W_lo (h : Window S M) (hr : 1 ≤ r) : 1 ≤ W S r :=
  Real.one_le_rpow hr h.pos.le

lemma W_hi (h : Window S M) (hr : 0 < r) (hu : r ≤ S.U) : W S r ≤ S.U := by
  refine (Real.rpow_le_rpow hr.le hu h.pos.le).trans ?_
  exact (Real.rpow_le_rpow_of_exponent_le (by linarith [h.large] : 1 ≤ S.U)
    h.saddle.slope.le).trans_eq (Real.rpow_one S.U)

lemma width_upper (h : Window S M) (hq : 0 < Q) (hu : Q ≤ S.U)
    (hr : 0 < r) (hr' : r ≤ S.U) : width S (V S Q) r ≤ 2*S.U := by
  have hp := h.saddle.pos
  have hd := h.pos
  refine (width_mono S hr (negative h hq hu).le).trans ?_
  change width S 0 r ≤ 2*S.U
  rw [width,sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  have hw := W_pos S hr
  rw [V_eq h,show 2 * (0 - -(W S r * Z S r / S.d)) / W S r = 2*Z S r / S.d by field_simp; ring,
    div_le_iff₀ hd]
  nlinarith [Z_le_two h hr hr',mul_le_mul_of_nonneg_left h.scale hp.le,h.large]

lemma mass_nn (h : Window S M) (Q : ℝ) : 0 ≤ mass S Q :=
  intervalIntegral.integral_nonneg h.saddle.span
    (fun _ hr => mu_nn S Q (h.saddle.basic.lp.trans_le hr.1))

theorem mass_bound (h : Window S M) (hq : 0 < Q) (hu : Q ≤ S.U) :
    mass S Q ≤ 2*S.U^3 := by
  have hp := h.saddle.pos
  have hd := h.pos
  let f := fun r => S.d*(W S r/r)
  have hi : IntervalIntegrable f volume S.l S.U := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le h.saddle.span]
    intro r hr
    have h₁ := h.saddle.basic.lp.trans_le hr.1
    exact (continuousAt_const.mul ((W_deriv S h₁).continuousAt.div
      continuousAt_id h₁.ne')).continuousWithinAt
  have he : (∫ r in S.l..S.U, f r) = W S S.U - W S S.l := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ hi
    rw [uIcc_of_le h.saddle.span]
    exact fun _ hr => W_deriv S (h.saddle.basic.lp.trans_le hr.1)
  have hh : mass S Q ≤ ∫ r in S.l..S.U, (2*S.U^2) * f r := by
    refine intervalIntegral.integral_mono_on h.saddle.span (mu_int h Q) (hi.const_mul _) ?_
    intro r hr
    have h₁ := h.saddle.basic.lp.trans_le hr.1
    have hw := W_pos S h₁
    have hb := width_upper h hq hu h₁ hr.2
    change W S r * 1 * width S (V S Q) r / r ≤ 2*S.U^2 * (S.d * (W S r/r))
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left h.scale hp.le]
  rw [intervalIntegral.integral_const_mul,he] at hh
  have he' := sub_le_self (W S S.U) (W_pos S h.saddle.basic.lp).le
  refine hh.trans ((mul_le_mul_of_nonneg_left (he'.trans (W_hi h hp le_rfl))
    (by positivity : 0 ≤ 2*S.U^2)).trans_eq ?_)
  ring

lemma below_turn (h : Window S M) (hl : M ≤ Q) (hu : Q ≤ S.U)
    (hr : r ≤ S.U) (he : V S r < V S Q) : r < Q := by
  by_contra! hh
  have hp : 2 ≤ Q := by linarith [h.saddle.low]
  exact he.not_ge ((V_strictMono h.saddle.basic).monotoneOn ⟨hp,hu⟩ ⟨hp.trans hh,hr⟩ hh)

lemma adjust_upper (h : Window S M) (hr : 0 < r) (hq : r ≤ Q) (hu : Q < S.U) :
    adjust S r ≤ S.U / side S Q ^ 2 := by
  have hp := h.saddle.pos
  have ht := hq.trans hu.le
  have hc := (coef_bounds h hr ht).2
  have hn := coef_pos h hr ht
  have hs := side_pos h.saddle hu
  have he : side S Q ≤ side S r :=
    sub_le_sub_left (div_le_div_of_nonneg_right hq hp.le) _
  have hd := ((sq_le_sq₀ hs.le (hs.le.trans he)).mpr he).trans
    ((side_sq h hr ht).le.trans (denom_bounds h hr ht).1)
  have hh := mul_le_mul_of_nonneg_right
    (show r-central S ≤ S.U by linarith [h.saddle.central_pos]) hn.le
  exact div_le_div₀ hp.le (hh.trans (mul_le_of_le_one_right hp.le hc)) (sq_pos_of_pos hs) hd

lemma reduced_upper (h : Window S M) (hl : M ≤ Q) (hu : Q < S.U) :
    reduced S Q ≤ (S.U / side S Q ^ 2) * mass S Q := by
  change _ ≤ _ * (∫ r in S.l..S.U, mu S Q r)
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on h.saddle.span (adjust_int h Q)
    ((mu_int h Q).const_mul _) ?_
  intro r hr
  have hp := h.saddle.basic.lp.trans_le hr.1
  by_cases he : V S r < V S Q
  · rw [mul_comm (mu S Q r)]
    exact mul_le_mul_of_nonneg_right (adjust_upper h hp (below_turn h hl hu.le hr.2 he).le hu)
      (mu_nn _ _ hp)
  simp [mu,density,width_zero hp (le_of_not_gt he)]

end CrossZero.Power.Upper.Triangle
