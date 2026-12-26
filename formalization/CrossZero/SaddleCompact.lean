module

public import CrossZero.SaddleIntegral
public import CrossZero.UpperBand

@[expose] public section

/-! The squared width on any fixed positive compact interval grows
without bound as the upper saddle recedes and d tends to zero. -/
noncomputable section
open Set Filter Topology Real
namespace CrossZero.Power.Upper

variable {S : Data} {M r η L t R : ℝ}

lemma compact_bounds (ht : 0 < t) (R : ℝ) :
    ∀ᶠ d in 𝓝 (0:ℝ), ∀ r ∈ Icc t R, r ^ d ∈ Ioo (1/2:ℝ) 2 := by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro r hr
  have hp := ht.trans_le hr.1
  have hc : ContinuousAt (fun z : ℝ × ℝ => z.2^z.1) (0,r) :=
    continuousAt_snd.rpow continuousAt_fst (Or.inl hp.ne')
  exact hc.eventually (Ioo_mem_nhds (by norm_num) (by norm_num))

lemma compact_rise (h : Saddle S M) (ht : 0 < t) (hu : 4 ≤ R)
    (hc : S.c*R < 1/4) (hw : ∀ r ∈ Icc t R, W S r ∈ Ioo (1/2:ℝ) 2) :
    StrictMonoOn (fun r => V S r + 4/t*r) (Icc t 4) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ ?_
  · exact fun r hr => ((V_cont S (ht.trans_le hr.1)).add
      (continuousAt_const.mul continuousAt_id)).continuousWithinAt
  intro r hr
  rw [interior_Icc] at hr
  have hp := ht.trans hr.1
  have hs := hr.2.le.trans hu
  have hf : force S r ≤ 1 := by
    have he := (mul_le_mul_of_nonneg_left hs h.basic.cnn).trans_lt hc
    unfold force
    nlinarith [mul_lt_mul_of_pos_right he hp]
  have hh : W S r * force S r ≤ 2 :=
    (mul_le_of_le_one_right (W_pos S hp).le hf).trans (hw r ⟨hr.1.le,hs⟩).2.le
  change 0 < deriv (V S + fun x => 4/t*x) r
  rw [((V_deriv h.basic hp).add ((hasDerivAt_id' r).const_mul (4/t))).deriv,
    div_add' _ _ _ hp.ne',div_pos_iff_of_pos_right hp]
  have he : 4 ≤ (4/t)*r := by
    rw [div_mul_eq_mul_div,le_div_iff₀ ht]; linarith [hr.1]
  linarith

theorem wide_of_bounds (h : Saddle S M) (ht : 0 < t) (ht' : t < 1/2) (hl : 0 < L)
    (hR : 8*(2*L + 16/t + 1) ≤ R) (hu : R ≤ S.U)
    (hc : S.c*R < 1/4) (hw : ∀ r ∈ Icc t R, W S r ∈ Ioo (1/2:ℝ) 2) :
    Wide S L t := by
  have h₄ : 4 ≤ R := by linarith [div_pos (by norm_num : (0:ℝ)<16) ht]
  have hh : Bounds S R := ⟨hc,fun r hr => hw r ⟨ht'.le.trans hr.1,hr.2⟩⟩
  have he := (high_rise hh h.basic).monotoneOn (left_mem_Icc.mpr h₄) (right_mem_Icc.mpr h₄) h₄
  have hp := h.energy (by linarith : 2 ≤ R) hu
  intro r hr
  have hv := (compact_rise h ht h₄ hc hw).monotoneOn hr
    (right_mem_Icc.mpr (hr.1.trans hr.2)) hr.2
  have hr' := ht.trans_le hr.1
  rw [radicand,le_div_iff₀ (W_pos S hr')]
  have hz := (hw r ⟨hr.1,hr.2.trans h₄⟩).2
  rw [show (4:ℝ)/t*4=16/t by ring] at hv
  linarith [mul_pos (div_pos (by norm_num : (0:ℝ)<4) ht) hr',mul_lt_mul_of_pos_left hz hl]

theorem width_eventually (M : ℝ) (hl : 0 < L) (ht : 0 < t) (ht' : t < 1/2) :
    ∀ᶠ x : ℝ × ℝ in 𝓝 0, x.2 < 0 →
      ∀ S, Saddle S M → S.d = -2*x.1 → S.c = -x.2 → S.U = top x.2 → Wide S L t := by
  let R := 8*(2*L+16/t+1)
  have hk : Tendsto (fun x : ℝ × ℝ => x.2) (𝓝 0) (𝓝 0) := continuousAt_snd
  have hb : Tendsto (fun x : ℝ × ℝ => -2*x.1) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun x : ℝ × ℝ => -2*x.1) by fun_prop).tendsto 0
  have hc : ∀ᶠ k in 𝓝 (0:ℝ), -k*R < 1/4 :=
    (show Continuous (fun k : ℝ => -k*R) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by norm_num))
  filter_upwards [hk.eventually (eventually_nhdsWithin_iff.mp
    (top_tendsto.eventually (eventually_ge_atTop R))),hk.eventually hc,
    hb.eventually (compact_bounds ht R)] with x hu hc' hw hx S hs hd he hU
  refine wide_of_bounds hs ht ht' hl (le_refl R) (hU.symm ▸ hu hx) ?_ ?_
  · rwa [he]
  unfold W
  rwa [hd]

end CrossZero.Power.Upper
