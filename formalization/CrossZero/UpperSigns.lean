module

public import CrossZero.UpperWeight
public import CrossZero.PositiveSigns
public import CrossZero.BaseLinear

@[expose] public section

/-! Two changes of sign on the α=0 slice. An endpoint comparison
avoids any estimate involving the relative rates of B and k. -/
noncomputable section
open Set Filter Topology Real
namespace CrossZero.Power.Upper
open Melnikov.Base

variable {S : Data} {M L Q D D' : ℝ}

lemma velocity_eq (hQ : Band S Q) (D : ℝ) :
    velocity (ref S) D Q = scale S Q * A S 0 1 D Q := by
  have hd : HasDerivAt (fun a => (perturb S 0 1 D a,Q)) (Melnikov.Base.direction D,0) 0 := by
    have h := hasDerivAt_id' (0:ℝ)
    have hc := hasDerivAt_const (0:ℝ) (0:ℝ)
    simpa [perturb,Melnikov.Base.direction] using ((hasDerivAt_const (0:ℝ) (-S.d/2)).prodMk
      ((hasDerivAt_const (0:ℝ) (-S.c)).prodMk (hc.prodMk
        (h.prodMk (h.mul_const D))))).prodMk (hasDerivAt_const 0 Q)
  have hh := ((ref_open hQ).f_joint_smooth.differentiableAt (by simp)).hasFDerivAt
  have hh' : HasFDerivAt (fun z : Params × ℝ => z.1.f z.2)
      (fderiv ℝ (fun z : Params × ℝ => z.1.f z.2) (ref S,Q)) (perturb S 0 1 D 0,Q) := by
    rw [perturb_zero]; exact hh
  exact (hh'.comp_hasDerivAt (f := fun a => (perturb S 0 1 D a,Q)) 0 hd).unique
    (split_variation hQ 0 1 D)

lemma moment_pos (h : Saddle S M) (hQ : M ≤ Q) (hu : Q ≤ S.U)
    {w : ℝ → ℝ} (hw : ContinuousOn w (Ioi 0)) (hp : ∀ r > 0, 0 < w r) :
    0 < moment S (V S Q) w := by
  have hc : ContinuousOn (density S (V S Q) w) (Icc S.l S.U) :=
    (density_continuous S (V S Q) hw).mono (fun _ hr => h.basic.lp.trans_le hr.1)
  have hv : 0 < width S (V S Q) 1 :=
    (width_pos one_pos).mpr (by
      linarith [h.middle (r := 1) (by norm_num) (by norm_num) hQ hu,W_pos S one_pos])
  refine intervalIntegral.integral_pos (by linarith [h.basic.lt,h.low,h.high] : S.l < S.U) hc ?_ ?_
  · exact fun _ hr => density_nn (h.basic.lp.trans hr.1) (hp _ (h.basic.lp.trans hr.1)).le
  exact ⟨1,⟨by linarith [h.basic.lt],by linarith [h.low,h.high]⟩,
    div_pos (mul_pos (mul_pos (W_pos S one_pos) (hp _ one_pos)) hv) one_pos⟩

lemma A_linear (h : Saddle S M) (D Q : ℝ) :
    A S 0 1 D Q = mass S Q - D * ((1-S.d)*inverse S Q) := by
  have hw : damp S 0 1 D = fun r => 1*(1:ℝ) + (-D*(1-S.d))*(1/r) := by
    funext r
    unfold damp
    ring
  unfold A mass inverse
  rw [hw,moment_linear h.basic.lp h.pos _ _ _
    (show ContinuousOn (fun _ : ℝ => (1:ℝ)) (Ioi 0) from continuousOn_const) inv_cont]
  ring

lemma A_cont (h : Saddle S M) (Q : ℝ) : Continuous (fun D => A S 0 1 D Q) := by
  simp_rw [A_linear h]
  fun_prop

lemma A_anti (h : Saddle S M) (hl : M ≤ Q) (hu : Q ≤ S.U)
    (he : D' < D) : A S 0 1 D Q < A S 0 1 D' Q := by
  rw [A_linear h,A_linear h]
  have hi : 0 < inverse S Q := moment_pos h hl hu inv_cont fun _ hr => one_div_pos.mpr hr
  exact sub_lt_sub_left (mul_lt_mul_of_pos_right he (mul_pos (sub_pos.mpr h.slope) hi)) _

lemma matched (h : Saddle S M) (hl : M < L) (hu : L < S.U)
    (hp : 0 < D) (hd : D ≤ 1) (hn : A S 0 1 D L < 0) :
    ∃ E ∈ Ioc 0 D, ∃ Q ∈ Ioo M S.U, A S 0 1 E Q < 0 ∧ 0 < A S 0 1 E S.U := by
  by_cases hh : 0 < A S 0 1 D S.U
  · exact ⟨D,⟨hp,le_rfl⟩,L,⟨hl,hu⟩,hn,hh⟩
  have h₀ : 0 < A S 0 1 0 S.U := by
    rw [A_linear h,zero_mul,sub_zero]
    exact moment_pos h h.high.le le_rfl continuousOn_const fun _ _ => one_pos
  obtain ⟨E,⟨he,he'⟩,hz⟩ := intermediate_value_Icc' hp.le (A_cont h S.U).continuousOn
    (show (0:ℝ) ∈ Icc (A S 0 1 D S.U) (A S 0 1 0 S.U) from ⟨le_of_not_gt hh,h₀.le⟩)
  change A S 0 1 E S.U = 0 at hz
  have he₀ : 0 < E := he.lt_of_ne (by intro e; rw [← e] at hz; exact h₀.ne' hz)
  have hdamp : 0 < damp S 0 1 E S.U := by
    rw [damp,zero_mul,add_zero,sub_pos,div_lt_iff₀ h.pos]
    have hb := mul_le_of_le_one_right (sub_pos.mpr h.slope).le (he'.trans hd)
    linarith [h.basic.dgt,h.low,h.high]
  obtain ⟨Q,hQ,hq⟩ := moment_drop h hl.le hu (damp_cont S 0 1 E) hdamp
  change A S 0 1 E Q < A S 0 1 E S.U at hq
  rw [hz] at hq
  obtain ⟨u,hu',hq'⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT he₀)).and
    (((A_cont h Q).continuousAt.eventually (gt_mem_nhds hq)).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨u,⟨hu'.1,hu'.2.le.trans he'⟩,Q,⟨hl.trans hQ.1,hQ.2⟩,hq',
    hz.symm.trans_lt (A_anti h h.high.le le_rfl hu'.2)⟩

theorem three_signs (h : Saddle S M) (hl : M < L) (hu : L < S.U)
    (hp : 0 < D) (hd : D ≤ 1) (hm : velocity (ref S) D M < 0) (hn : 0 < velocity (ref S) D L) :
    ∃ E Q R : ℝ, 0 < E ∧ M < Q ∧ Q < R ∧ R < S.U ∧
      0 < A S 0 1 E M ∧ A S 0 1 E Q < 0 ∧ 0 < A S 0 1 E R := by
  have hb := h.band hl.le hu
  rw [velocity_eq hb] at hn
  rw [velocity_eq h.1] at hm
  have h₁ := pos_of_mul_neg_right hm (scale_neg h.1).le
  have h₂ := neg_of_mul_pos_right hn (scale_neg hb).le
  obtain ⟨E,he,Q,hQ,hq,hs⟩ := matched h hl hu hp hd h₂
  have hc : ContinuousAt (A S 0 1 E) S.U :=
    (moment_continuous h.basic.lp h.span (damp_cont S 0 1 E)).continuousAt.comp (V_cont _ h.pos)
  obtain ⟨R,hR,hr⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT hQ.2)).and
    ((hc.eventually (lt_mem_nhds hs)).filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨E,Q,R,he.1,hQ.1,hR.1,hR.2,?_,hq,hr⟩
  rcases he.2.eq_or_lt with rfl|hh
  · exact h₁
  exact h₁.trans (A_anti h le_rfl h.high.le hh)

end CrossZero.Power.Upper
