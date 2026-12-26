module

public import CrossZero.SaddleMargin

@[expose] public section

/-! Estimate for the first moment at the terminal energy. The
bound is proportional to the exact defect from the triangular case. -/
noncomputable section
open Set Filter Topology Real
namespace CrossZero.Power.Upper

variable {S : Data} {M r η L t : ℝ}

def score (S : Data) (L η r : ℝ) :=
  correction S L η r + factor S L / central S * prim S (V S S.U) id r -
    (factor S L + defect S*(L/8))*prim S (V S S.U) (fun _ => 1) r

lemma density_eq (S : Data) (w : ℝ → ℝ) (r : ℝ) :
    density S (V S S.U) w r = rho S r * w r := by
  unfold rho density
  ring

lemma score_deriv (h : Saddle S M) (hr : 0 < r) (hu : r < S.U) (L η : ℝ) :
    HasDerivAt (score S L η) (rho S r *
      (slope S L η r + factor S L*tilt S r - defect S*(L/8))) r := by
  have ha := (prim_deriv h.basic (V S S.U) continuousOn_id hr).const_mul (factor S L / central S)
  have hb := (prim_deriv h.basic (V S S.U)
    (show ContinuousOn (fun _ : ℝ => (1:ℝ)) (Ioi 0) from continuousOn_const) hr).const_mul
      (factor S L + defect S*(L/8))
  refine (((correction_deriv h hr hu L η).add ha).sub hb).congr_deriv ?_
  rw [density_eq,density_eq,id_eq,tilt]
  ring

lemma score_cont (h : Saddle S M) (hd : 0 < defect S) (L η : ℝ) :
    ContinuousOn (score S L η) (Icc S.l S.U) := by
  have hp {w : ℝ → ℝ} (hw : ContinuousOn w (Ioi 0)) :
      ContinuousOn (prim S (V S S.U) w) (Icc S.l S.U) := fun _ hr =>
    (prim_deriv h.basic _ hw (h.basic.lp.trans_le hr.1)).continuousAt.continuousWithinAt
  exact ((correction_cont h hd L η).add (continuousOn_const.mul (hp continuousOn_id))).sub
    (continuousOn_const.mul (hp continuousOn_const))

lemma score_mono (h : Saddle S M) (hd : 0 < defect S) (hl : 0 < L) (hη : 0 < η)
    (hd' : S.d ≤ η) (he : L*η ≤ 1/8) (ht : t < 1/2)
    (hc : ∀ r ∈ Ioc 0 t, 1/2 ≤ cut η r) (hw : Wide S L t) :
    MonotoneOn (score S L η) (Icc S.l S.U) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (score_cont h hd L η) ?_ ?_
  · intro r hr
    rw [interior_Icc] at hr
    exact (score_deriv h (h.basic.lp.trans hr.1) hr.2 L η).differentiableAt.differentiableWithinAt
  intro r hr
  rw [interior_Icc] at hr
  have hp := h.basic.lp.trans hr.1
  rw [(score_deriv h hp hr.2 L η).deriv]
  rcases le_total 0 (radicand S r) with hz|hz
  · exact mul_nonneg (rho_nonneg S hp)
      (sub_nonneg.mpr (slope_bound h hd hl hη hd' he ht hc hw hp hr.2 hz))
  simp [rho_eq,Real.sqrt_eq_zero_of_nonpos hz]

theorem first_bound (h : Saddle S M) (hd : 0 < defect S) (hl : 0 < L) (hη : 0 < η)
    (hd' : S.d ≤ η) (he : L*η ≤ 1/8) (ht : t < 1/2)
    (hc : ∀ r ∈ Ioc 0 t, 1/2 ≤ cut η r) (hw : Wide S L t) :
    (factor S L + defect S*(L/8)) * mass S S.U ≤ factor S L / central S * first S S.U := by
  have hh := score_mono h hd hl hη hd' he ht hc hw (left_mem_Icc.mpr h.span)
    (right_mem_Icc.mpr h.span) h.span
  rw [score,score,correction_zero h.basic.lp h.floor.le,correction_zero h.pos le_rfl] at hh
  simp only [prim,intervalIntegral.integral_same,mul_zero,zero_add,sub_zero] at hh
  exact sub_nonneg.mp hh

lemma mass_pos (h : Saddle S M) : 0 < mass S S.U :=
  moment_pos h h.high.le le_rfl continuousOn_const (fun _ _ => one_pos)

theorem first_strict (h : Saddle S M) (hd : 0 < defect S) (hl : 0 < L) (hη : 0 < η)
    (hd' : S.d ≤ η) (he : L*η ≤ 1/8) (ht : t < 1/2)
    (hc : ∀ r ∈ Ioc 0 t, 1/2 ≤ cut η r) (hw : Wide S L t) (hsmall : defect S*L ≤ 1) :
    (central S + defect S*(L/64)) * mass S S.U < first S S.U := by
  obtain ⟨hf,hf'⟩ := factor_mem h hd hl hsmall
  have hh := first_bound h hd hl hη hd' he ht hc hw
  have hp := h.center_inside.1
  have hu : factor S L / central S ≤ 4 :=
    (div_le_self hf.le h.central_pos).trans hf'
  apply lt_of_mul_lt_mul_left _ (div_pos hf hp).le
  refine lt_of_lt_of_le ?_ hh
  rw [← mul_assoc]
  refine mul_lt_mul_of_pos_right ?_ (mass_pos h)
  rw [mul_add,div_mul_cancel₀ _ hp.ne']
  linarith [mul_le_mul_of_nonneg_right hu (mul_pos hd hl).le,mul_pos hd hl]

end CrossZero.Power.Upper
