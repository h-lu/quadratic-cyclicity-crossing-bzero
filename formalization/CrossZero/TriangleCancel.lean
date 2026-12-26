module

public import CrossZero.TriangleFactor

@[expose] public section

/-! The term eliminated from the Abelian integral has a primitive
depending only on the potential. Both endpoints lie above the energy. -/
noncomputable section
open Set Filter Topology Real MeasureTheory
namespace CrossZero.Power.Upper.Triangle

def kernel (S : Data) (e v : ℝ) := √(2*(e-v)/(-S.d*v))
def potentialPrim (S : Data) (e v : ℝ) := ∫ z in e..v, kernel S e z
def mu (S : Data) (Q r : ℝ) := density S (V S Q) (fun _ => 1) r
def reduced (S : Data) (Q : ℝ) := ∫ r in S.l..S.U, mu S Q r * adjust S r

variable {S : Data} {M Q r t L R K D : ℝ}

lemma mu_nn (S : Data) (Q : ℝ) (hr : 0 < r) : 0 ≤ mu S Q r :=
  density_nn hr zero_le_one

lemma mu_cont (S : Data) (Q : ℝ) : ContinuousOn (mu S Q) (Ioi 0) :=
  density_continuous _ _ continuousOn_const

lemma mu_int (h : Window S M) (Q : ℝ) : IntervalIntegrable (mu S Q) volume S.l S.U :=
  density_integrable _ _ continuousOn_const h.saddle.basic.lp h.saddle.pos

lemma adjust_cont (h : Window S M) : ContinuousOn (adjust S) (Icc S.l S.U) := by
  have hf : Continuous (fun r => (r-central S) * coef S r) := by unfold coef; fun_prop
  have hg : Continuous (denom S) := by unfold denom Z poly side; fun_prop
  exact hf.continuousOn.div hg.continuousOn
    (fun _ hr => (denom_pos h (h.saddle.basic.lp.trans_le hr.1) hr.2).ne')

lemma adjust_int (h : Window S M) (Q : ℝ) :
    IntervalIntegrable (fun r => mu S Q r * adjust S r) volume S.l S.U := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le h.saddle.span]
  exact ((mu_cont _ _).mono (show Icc S.l S.U ⊆ Ioi (0:ℝ) from fun _ hr => h.saddle.basic.lp.trans_le hr.1)).mul (adjust_cont h)

lemma potential_zero (h : Window S M) {e v : ℝ} (hh : e ≤ v) (hv : v < 0) :
    potentialPrim S e v = 0 := by
  have he : EqOn (kernel S e) (fun _ => 0) (uIcc e v) := by
    rw [uIcc_of_le hh]
    intro r hr
    exact sqrt_eq_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith [hr.1])
      (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr h.pos.le) (hr.2.trans hv.le)))
  rw [potentialPrim,intervalIntegral.integral_congr he]
  simp

lemma potential_deriv (h : Window S M) {e v : ℝ} (he : e < 0) (hv : v < 0) :
    HasDerivAt (potentialPrim S e) (kernel S e v) v := by
  have hc : ContinuousOn (kernel S e) (Iio 0) := by
    unfold kernel
    have hf : Continuous (fun v => 2*(e-v)) := by fun_prop
    have hg : Continuous (fun v => -S.d*v) := by fun_prop
    exact (hf.continuousOn.div hg.continuousOn
      (s := Iio (0:ℝ)) (fun _ hr => mul_ne_zero (neg_ne_zero.mpr h.pos.ne') (ne_of_lt hr))).sqrt
  have hi : uIcc e v ⊆ Iio 0 := fun _ hr => hr.2.trans_lt (max_lt he hv)
  exact intervalIntegral.integral_hasDerivAt_right (hc.mono hi).intervalIntegrable
    (hc.stronglyMeasurableAtFilter isOpen_Iio _ hv) (hc.continuousAt (Iio_mem_nhds hv))

lemma kernel_eq (h : Window S M) (hr : 0 < r) (hu : r ≤ S.U) (e : ℝ) :
    kernel S e (V S r) = width S e r / √(Z S r) := by
  have hd := h.pos
  have hh : -S.d * V S r = W S r * Z S r := by rw [V_eq h]; field_simp
  rw [kernel,hh,← div_div,Real.sqrt_div' _ (Z_pos h hr hu).le,width]

lemma primitive_deriv (h : Window S M) (hq : 0 < Q) (hu : Q ≤ S.U)
    (hr : 0 < r) (hr' : r ≤ S.U) :
    HasDerivAt (fun x => central S * potentialPrim S (V S Q) (V S x))
      (density S (V S Q) (damp S 1 (-central S) 0) r -
        gap S * (mu S Q r * adjust S r)) r := by
  refine (((potential_deriv h (negative h hq hu) (negative h hr hr')).comp r
    (V_deriv h.saddle.basic hr)).const_mul (central S)).congr_deriv ?_
  rw [kernel_eq h hr hr',force_tilt h.saddle,mul_left_comm (gap S),adjust_eq h hr hr']
  have hc := h.saddle.center_inside.1
  unfold mu density damp tilt
  field_simp
  ring

theorem cancellation (h : Window S M) (hl : M ≤ Q) (hu : Q ≤ S.U) :
    A S 1 (-central S) 0 Q = gap S * reduced S Q := by
  have hq : 2 ≤ Q := by linarith [h.saddle.low]
  have hp : 0 < Q := by linarith
  have he := h.saddle.energy hq hu
  have hd (r) (hr : r ∈ uIcc S.l S.U) := primitive_deriv h hp hu
    (h.saddle.basic.lp.trans_le ((uIcc_of_le h.saddle.span) ▸ hr : r ∈ Icc S.l S.U).1)
    (((uIcc_of_le h.saddle.span) ▸ hr : r ∈ Icc S.l S.U).2)
  have hi := density_integrable S (V S Q) (damp_cont S 1 (-central S) 0)
    h.saddle.basic.lp h.saddle.pos
  have hj := (adjust_int h Q).const_mul (gap S)
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hi.sub hj)
  simp only [intervalIntegral.integral_sub hi hj,intervalIntegral.integral_const_mul,
    potential_zero h he (negative h h.saddle.pos le_rfl),
    potential_zero h (he.trans h.saddle.floor.le) (negative h h.saddle.basic.lp h.saddle.span),
    mul_zero,sub_zero] at hh
  exact sub_eq_zero.mp hh

lemma formula (h : Window S M) (hl : M ≤ Q) (hu : Q ≤ S.U) (K D : ℝ) :
    A S 1 (-(central S + gap S*K)) (gap S*D) Q =
      gap S * (reduced S Q - K * mass S Q - D * ((1-S.d)*inverse S Q)) := by
  have hh := cancellation h hl hu
  rw [A_first h.saddle] at hh
  rw [A_first h.saddle]
  linarith

end CrossZero.Power.Upper.Triangle
