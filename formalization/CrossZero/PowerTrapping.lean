module

public import CrossZero.PowerWidth

@[expose] public section

/-! Trapping in a compact power-law level. -/
noncomputable section
open Set Filter Topology Real
namespace CrossZero.Power

variable {S : Data} {Q σ T : ℝ} {γ : ℝ → Plane} {z : Plane}

lemma start_mem (h : Band S Q) : upperTurn 0 Q ∈ level S Q := by
  refine ⟨?_,E_turn S Q⟩
  change q (upperTurn 0 Q) ∈ Icc S.l S.U
  rw [q_upperTurn]
  exact ⟨by linarith [h.basic.lt,h.large],h.upper.le⟩

lemma conserved (h : Basic S) (hd : Segment (σ • (ref S).field) γ T) (hp : 0 < q (γ 0)) :
    ∀ t ∈ Icc 0 T, 0 < q (γ t) ∧ E S (γ t) = E S (γ 0) := by
  have hc := hd.continuousOn
  have hq := continuous_q.comp_continuousOn hc
  have hpos (t) (ht : t ∈ Icc 0 T) : 0 < q (γ t) := by
    have he := ode_integrating_factor (a := fun r => σ*(γ r).1) (b := fun _ => 0)
      (y := q ∘ γ) (ht.1.trans ht.2) (continuousOn_const.mul hc.fst) continuousOn_const hq
      (fun r hr => by
        have h := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt r
          (hd r (Ico_subset_Icc_self hr))).const_add 1
        rw [QuadField.eval_smul,ref_eval] at h
        refine (h.congr_deriv ?_).hasDerivWithinAt
        simp [mul_assoc]) t ht
    simp only [Function.comp_apply,mul_zero,intervalIntegral.integral_zero,add_zero] at he
    rw [he]
    exact mul_pos (exp_pos _) hp
  have hE (t) (ht : t ∈ Icc 0 T) := E_deriv h (hd t ht) (hpos t ht)
  exact fun t ht => ⟨hpos t ht,constant_of_has_deriv_right_zero
    (fun s hs => (hE s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hE s (Ico_subset_Icc_self hs)).hasDerivWithinAt) t ht⟩

lemma level_traps (h : Band S Q)
    (hd : Segment (σ • (ref S).field) γ T) (hz : γ 0 = upperTurn 0 Q) :
    ∀ t ∈ Icc 0 T, γ t ∈ level S Q := by
  intro t ht
  have h₀ : q (γ 0) = Q := by rw [hz,q_upperTurn]
  have he (r) (hr : r ∈ Icc 0 t) : E S (γ r) = V S Q := by
    rw [(conserved h.basic hd (by linarith [h.pos]) r ⟨hr.1,hr.2.trans ht.2⟩).2,hz,E_turn]
  have hc : ContinuousOn (q ∘ γ) (Icc 0 t) :=
    (continuous_q.comp_continuousOn hd.continuousOn).mono (Icc_subset_Icc_right ht.2)
  have hf : S.l < Q := by linarith [h.basic.lt,h.large]
  refine ⟨⟨?_,?_⟩,he t (right_mem_Icc.mpr ht.1)⟩
  · by_contra! hh
    obtain ⟨r,hr,heq⟩ := intermediate_value_Icc' ht.1 hc
      (show S.l ∈ Icc (q (γ t)) (q (γ 0)) from ⟨hh.le,hf.le.trans_eq h₀.symm⟩)
    have hmem : γ r ∈ level S Q :=
      ⟨show (q ∘ γ) r ∈ Icc S.l S.U by rw [heq]; exact ⟨le_rfl,by linarith [h.upper]⟩,he r hr⟩
    exact (level_strict h hmem).1.ne heq.symm
  · by_contra! hh
    obtain ⟨r,hr,heq⟩ := intermediate_value_Icc ht.1 hc
      (show S.U ∈ Icc (q (γ 0)) (q (γ t)) from ⟨h₀.trans_le h.upper.le,hh.le⟩)
    have hmem : γ r ∈ level S Q :=
      ⟨show (q ∘ γ) r ∈ Icc S.l S.U by rw [heq]; exact ⟨by linarith [h.upper],le_rfl⟩,he r hr⟩
    exact (level_strict h hmem).2.ne heq

end CrossZero.Power
