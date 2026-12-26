module

public import CrossZero.Potential

@[expose] public section

/-! The compact connected part of a regular energy level cannot escape
through q=0 or cross the level of the upper saddle. -/
noncomputable section
open Set Filter Topology Real
namespace CrossZero.Melnikov

variable {S Q σ T : ℝ} {γ : ℝ → Plane} {z : Plane}

def level (S Q : ℝ) : Orbit :=
  (q ⁻¹' Icc (floorQ S) S) ∩ E S ⁻¹' {V S Q}

lemma level_pos (hz : z ∈ level S Q) : 0 < q z := (exp_pos _).trans_le hz.1.1

lemma level_strict (hQ : 64 ≤ Q) (hu : Q < S) (hz : z ∈ level S Q) :
    q z ∈ Ioo (floorQ S) S := by
  have he : z.1^2/2 + V S (q z) = V S Q := hz.2
  have hv : V S (q z) ≤ V S Q := by linarith [sq_nonneg z.1]
  refine ⟨hz.1.1.lt_of_ne ?_,hz.1.2.lt_of_ne ?_⟩
  · intro e
    rw [← e] at hv
    exact (V_floor (show 1 < S by linarith)).not_ge (hv.trans (V_high_upper hQ hu.le))
  intro e
  rw [e] at hv
  exact (V_strictMono S ⟨by linarith,hu.le⟩ ⟨by linarith,le_rfl⟩ hu).not_ge hv

lemma level_compact (hQ : 64 ≤ Q) (hu : Q < S) : IsCompact (level S Q) := by
  have hc : ContinuousOn (E S) (q ⁻¹' Icc (floorQ S) S) := by
    intro z hz
    have hq : 0 < q z := (exp_pos _).trans_le hz.1
    exact ((show ContinuousAt (fun z : Plane => z.1^2/2) z by fun_prop).add
      ((V_deriv S hq).continuousAt.comp continuous_q.continuousAt)).continuousWithinAt
  have hk : IsCompact (Icc (-2*S) (2*S) ×ˢ Icc (floorQ S-1) (S-1)) :=
    isCompact_Icc.prod isCompact_Icc
  refine hk.of_isClosed_subset (hc.preimage_isClosed_of_isClosed
    (isClosed_Icc.preimage continuous_q) isClosed_singleton) ?_
  intro z hz
  have hp := level_pos hz
  obtain ⟨hl,hs⟩ := level_strict hQ hu hz
  have hv := V_lower (show 1 < S by linarith) hp.le hs.le
  have he : z.1^2/2 + V S (q z) = V S Q := hz.2
  have hx : |z.1| ≤ 2*S := by
    rw [← sq_le_sq₀ (abs_nonneg _) (by linarith : 0 ≤ 2*S),sq_abs]
    nlinarith [Real.log_le_sub_one_of_pos hp,V_high_upper hQ hu.le]
  have hx' := abs_le.mp hx
  refine ⟨⟨by linarith [hx'.1],hx'.2⟩,?_⟩
  unfold q at hl hs
  exact ⟨by linarith,by linarith⟩

lemma start_mem (hQ : 64 ≤ Q) (hu : Q < S) : upperTurn 0 Q ∈ level S Q := by
  refine ⟨?_,E_turn S Q⟩
  change q (upperTurn 0 Q) ∈ Icc (floorQ S) S
  rw [q_upperTurn]
  exact ⟨by linarith [floor_lt (show 1 < S by linarith)],hu.le⟩

lemma conserved (hd : Segment (σ • (ref S).field) γ T) (hp : 0 < q (γ 0)) :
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
  have hE (t) (ht : t ∈ Icc 0 T) := E_deriv (hd t ht) (hpos t ht)
  exact fun t ht => ⟨hpos t ht,constant_of_has_deriv_right_zero
    (fun s hs => (hE s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hE s (Ico_subset_Icc_self hs)).hasDerivWithinAt) t ht⟩

lemma level_traps (hQ : 64 ≤ Q) (hu : Q < S)
    (hd : Segment (σ • (ref S).field) γ T) (hz : γ 0 = upperTurn 0 Q) :
    ∀ t ∈ Icc 0 T, γ t ∈ level S Q := by
  intro t ht
  have h₀ : q (γ 0) = Q := by rw [hz,q_upperTurn]
  have he (r) (hr : r ∈ Icc 0 t) : E S (γ r) = V S Q := by
    rw [(conserved hd (by linarith) r ⟨hr.1,hr.2.trans ht.2⟩).2,hz,E_turn]
  have hc : ContinuousOn (q ∘ γ) (Icc 0 t) :=
    (continuous_q.comp_continuousOn hd.continuousOn).mono (Icc_subset_Icc_right ht.2)
  have hf : floorQ S < Q := by linarith [floor_lt (show 1 < S by linarith)]
  refine ⟨⟨?_,?_⟩,he t (right_mem_Icc.mpr ht.1)⟩
  · by_contra! hh
    obtain ⟨r,hr,heq⟩ := intermediate_value_Icc' ht.1 hc
      (show floorQ S ∈ Icc (q (γ t)) (q (γ 0)) from ⟨hh.le,hf.le.trans_eq h₀.symm⟩)
    have hmem : γ r ∈ level S Q :=
      ⟨show (q ∘ γ) r ∈ Icc (floorQ S) S by rw [heq]; exact ⟨le_rfl,by linarith⟩,he r hr⟩
    exact (level_strict hQ hu hmem).1.ne heq.symm
  · by_contra! hh
    obtain ⟨r,hr,heq⟩ := intermediate_value_Icc ht.1 hc
      (show S ∈ Icc (q (γ 0)) (q (γ t)) from ⟨h₀.trans_le hu.le,hh.le⟩)
    have hmem : γ r ∈ level S Q :=
      ⟨show (q ∘ γ) r ∈ Icc (floorQ S) S by rw [heq]; exact ⟨by linarith,le_rfl⟩,he r hr⟩
    exact (level_strict hQ hu hmem).2.ne heq

end CrossZero.Melnikov
