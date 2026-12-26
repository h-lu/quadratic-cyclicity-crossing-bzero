module

public import CrossZero.UpperDrop
public import CrossZero.PowerMoments

@[expose] public section

/-! Upper endpoint dominance for any continuous weight positive at
the upper saddle. The lower endpoint term is removed by a primitive. -/
noncomputable section
open Set Filter Topology Real MeasureTheory
namespace CrossZero.Power.Upper

variable {S : Data} {M L Q C r : ℝ} {w : ℝ → ℝ}

def coef (S : Data) (w : ℝ → ℝ) (C r : ℝ) :=
  (√(W S r)*w r + C*W S r*force S r)/r

lemma force_cont (S : Data) : Continuous (force S) := by unfold force; fun_prop

lemma coef_cont (S : Data) (hw : ContinuousOn w (Ioi 0)) (C : ℝ) :
    ContinuousOn (coef S w C) (Ioi 0) := by
  have hz : ContinuousOn (W S) (Ioi 0) := fun _ hr => (W_deriv S hr).continuousAt.continuousWithinAt
  exact ((hz.sqrt.mul hw).add
    ((continuousOn_const.mul hz).mul (force_cont S).continuousOn)).div
      continuousOn_id (fun _ hr => ne_of_gt hr)

lemma density_sheet (hr : 0 < r) (S : Data) (e : ℝ) (w : ℝ → ℝ) :
    density (S) e w r = √(W S r)*w r*sheet S e r/r := by
  have hp := W_pos S hr
  change W S r * w r * √(2*(e-V S r)/W S r)/r = _
  by_cases he : V S r ≤ e
  · rw [Real.sqrt_div (by linarith : 0 ≤ 2*(e-V S r))]
    have := Real.sqrt_pos.mpr hp
    unfold sheet
    field_simp
    rw [Real.sq_sqrt hp.le]
    ring
  rw [Real.sqrt_eq_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (show 2*(e-V S r) ≤ 0 by linarith) hp.le),sheet,
    Real.sqrt_eq_zero_of_nonpos (by linarith : 2*(e-V S r) ≤ 0)]
  simp

lemma primitive_deriv (h : Saddle S M) (hr : 0 < r) (e : ℝ) :
    HasDerivAt (fun x => Melnikov.cubic (2*(e-V S x))/3)
      (W S r * force S r * sheet S e r /r) r := by
  have hd := ((V_deriv h.basic hr).const_sub e).const_mul 2
  refine (((Melnikov.cubic_deriv _).comp r hd).div_const 3).congr_deriv ?_
  change 3/2 * sheet S e r * (2 * -(-W S r * force S r / r)) /3 = _
  ring

lemma integral_zero (h : Saddle S M) (hq : 2 ≤ Q) (hu : Q ≤ S.U) :
    (∫ r in S.l..S.U, W S r * force S r * sheet S (V S Q) r/r) = 0 := by
  have hc : ContinuousOn (fun r => W S r * force S r * sheet S (V S Q) r/r)
      (uIcc S.l S.U) := by
    rw [uIcc_of_le h.span]
    intro r hr
    have hp := h.basic.lp.trans_le hr.1
    exact ((((W_deriv S hp).continuousAt.mul (force_cont S).continuousAt).mul
      (sheet_continuous hp S (V S Q))).div continuousAt_id hp.ne').continuousWithinAt
  have hv := h.energy hq hu
  have hf := hv.trans_lt h.floor
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r hr => primitive_deriv h
    (h.basic.lp.trans_le (show r ∈ Icc S.l S.U from (uIcc_of_le h.span) ▸ hr).1) _) hc.intervalIntegrable]
  simp only [Melnikov.cubic,Real.sqrt_eq_zero_of_nonpos
    (show 2*(V S Q-V S S.U) ≤ 0 by linarith),Real.sqrt_eq_zero_of_nonpos
    (show 2*(V S Q-V S S.l) ≤ 0 by linarith),mul_zero,zero_div,sub_zero]

lemma coef_integrable (S : Data) (hw : ContinuousOn w (Ioi 0)) (C e : ℝ)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun r => coef S w C r * sheet S e r) volume a b := by
  refine ContinuousOn.intervalIntegrable ?_
  intro r hr
  have hp : 0 < r := (lt_min ha hb).trans_le hr.1
  exact (((coef_cont _ hw _).continuousAt (Ioi_mem_nhds hp)).mul
    (sheet_continuous hp _ _)).continuousWithinAt

lemma adjusted (h : Saddle S M) (hq : 2 ≤ Q) (hu : Q ≤ S.U)
    (hw : ContinuousOn w (Ioi 0)) (C : ℝ) :
    moment S (V S Q) w =
      ∫ r in S.l..S.U, coef S w C r * sheet S (V S Q) r := by
  have hi := coef_integrable S hw C (V S Q) h.basic.lp h.pos
  have hd := density_integrable S (V S Q) hw h.basic.lp h.pos
  have he : (∫ r in S.l..S.U, coef S w C r * sheet S (V S Q) r) -
      moment S (V S Q) w = C *
      (∫ r in S.l..S.U, W S r * force S r * sheet S (V S Q) r/r) := by
    unfold moment prim
    rw [← intervalIntegral.integral_sub hi hd,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le h.span]
    intro r hr
    dsimp only
    rw [density_sheet (h.basic.lp.trans_le hr.1),coef]
    ring
  rwa [integral_zero h hq hu,mul_zero,sub_eq_zero,eq_comm] at he

lemma repair_lower (h : Saddle S M) (hw : ContinuousOn w (Ioi 0)) :
    ∃ C, ∀ r ∈ Icc S.l (1/2), 0 ≤ coef S w C r := by
  have hp (r : ℝ) (hr : r ∈ Icc S.l (1/2)) := h.basic.lp.trans_le hr.1
  have hb (r : ℝ) (hr : r ∈ Icc S.l (1/2)) : 0 < W S r * force S r :=
    mul_pos (W_pos S (hp r hr)) (h.basic.low hr.2)
  have hc : ContinuousOn (fun r => -(√(W S r)*w r)/(W S r * force S r)) (Icc S.l (1/2)) := by
    intro r hr
    have hz := (W_deriv S (hp r hr)).continuousAt
    exact (((hz.sqrt.mul (hw.continuousAt (Ioi_mem_nhds (hp r hr)))).neg).div
      (hz.mul (force_cont S).continuousAt) (hb r hr).ne').continuousWithinAt
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨C,fun r hr => div_nonneg ?_ (hp r hr).le⟩
  have he := hC r hr
  rw [Real.norm_eq_abs,abs_le] at he
  linarith [(div_le_iff₀ (hb r hr)).mp he.2]

theorem moment_drop (h : Saddle S M) (hl : M ≤ L) (hu : L < S.U)
    (hw : ContinuousOn w (Ioi 0)) (he : 0 < w S.U) :
    ∃ Q ∈ Ioo L S.U, moment S (V S Q) w < moment S (V S S.U) w := by
  obtain ⟨C,hC⟩ := repair_lower h hw
  have hc : 0 < coef S w C S.U := by
    rw [coef,h.force_eq,Melnikov.force_saddle h.pos,mul_zero,add_zero]
    exact div_pos (mul_pos (sqrt_pos.mpr (W_pos S h.pos)) he) h.pos
  obtain ⟨Q,hQ,hg⟩ := saddle_dominates h hl hu (coef_cont S hw C) hC hc
  refine ⟨Q,hQ,sub_pos.mp ?_⟩
  have hh : 2 ≤ Q := by linarith [h.low,hQ.1]
  rw [adjusted h (hh.trans hQ.2.le) le_rfl hw C,adjusted h hh hQ.2.le hw C,
    ← intervalIntegral.integral_sub (coef_integrable S hw C _ h.basic.lp h.pos)
      (coef_integrable S hw C _ h.basic.lp h.pos)]
  simpa only [diff,mul_sub] using hg

end CrossZero.Power.Upper
