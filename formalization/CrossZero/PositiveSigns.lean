module

public import CrossZero.PositiveDrop

@[expose] public section

/-! Four strict signs on compact regular intervals in each positive
slice, with B fixed and the saddle arbitrarily high. -/
noncomputable section
open Set Filter Topology Real MeasureTheory
namespace CrossZero.Power

lemma moment_continuous {S : Data} (hl : 0 < S.l) (hu : S.l ≤ S.U)
    {w : ℝ → ℝ} (hw : ContinuousOn w (Ioi 0)) : Continuous (fun e => moment S e w) := by
  let g := fun r => max S.l r
  have hg : Continuous g := continuous_const.max continuous_id
  have hp (r) : 0 < g r := hl.trans_le (le_max_left _ _)
  have hc : Continuous (w ∘ g) := hw.comp_continuous hg hp
  let f := fun e r => density S e w (g r)
  have hf : Continuous (Function.uncurry f) := by
    have h₁ : Continuous (fun p : ℝ × ℝ => w (g p.2)) := hc.comp continuous_snd
    have h₂ : Continuous (fun p : ℝ × ℝ => g p.2) := hg.comp continuous_snd
    have h₃ : Continuous (fun p : ℝ × ℝ => W S (g p.2)) :=
      continuous_iff_continuousAt.mpr fun p => (W_deriv S (hp p.2)).continuousAt.tendsto.comp
        h₂.continuousAt
    have h₄ : Continuous (fun p : ℝ × ℝ => V S (g p.2)) :=
      continuous_iff_continuousAt.mpr fun p => (V_cont S (hp p.2)).tendsto.comp h₂.continuousAt
    have h₅ : Continuous (fun p : ℝ × ℝ => width S p.1 (g p.2)) :=
      ((continuous_const.mul (continuous_fst.sub h₄)).div h₃ (fun p => (W_pos S (hp p.2)).ne')).sqrt
    exact ((h₃.mul h₁).mul h₅).div h₂ (fun p => (hp _).ne')
  have he : (fun e => moment S e w) = fun e => ∫ r in S.l..S.U, f e r := by
    funext e
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hu]
    intro r hr
    simp only [f,g,max_eq_right hr.1]
  rw [he]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf _ _

namespace Positive

variable {t S M : ℝ}

lemma J_continuous (h : small t) (hs : Large t S) (K D : ℝ) :
    ContinuousAt (J (data t S) K D) S :=
  (moment_continuous (S := data t S) (floor_pos t (hs.pos h)) (floor_span h hs)
    (weight_cont K D)).continuousAt.comp (V_cont _ (hs.pos h))

theorem four_signs (h : small t) (hM : Large t M) :
    ∀ᶠ S in atTop, ∃ b δ L Q R : ℝ, M < L ∧ L < Q ∧ Q < R ∧ R < S ∧
      A (data t S) 1 b δ M < 0 ∧ 0 < A (data t S) 1 b δ L ∧
      A (data t S) 1 b δ Q < 0 ∧ 0 < A (data t S) 1 b δ R := by
  let K := M+1
  have hK : 0 ≤ K := by unfold K; linarith [hM.pos h]
  obtain ⟨L,hL⟩ := exists_gt (max (K+1) ((8192*(K+1)/t)^2))
  have hk := (le_max_left _ _).trans_lt hL
  have hm : M < L := by unfold K at hk; linarith
  have hl := hM.mono hm.le
  have hb : 8192*(K+1)/t < √L := (Real.lt_sqrt (by have := h.1; positivity)).mpr
    ((le_max_right _ _).trans_lt hL)
  filter_upwards [three_signs h hl hK hk hb] with S hs
  obtain ⟨Q,⟨hq,hq'⟩,D,hD,hD',hn,hp⟩ := hs
  have hs₀ := hl.mono (hq.trans hq').le
  obtain ⟨R,hr,hR⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT hq')).and
    (((J_continuous h hs₀ K D).eventually (lt_mem_nhds hp)).filter_mono nhdsWithin_le_nhds)).exists
  have hd : (data t S).d ≠ 1 := by change -t ≠ 1; linarith [h.1]
  refine ⟨-K,D/(1-(data t S).d),L,Q,R,hm,hq,hr.1,hr.2,?_⟩
  rw [A_eq_J hd M K D,A_eq_J hd L K D,A_eq_J hd Q K D,A_eq_J hd R K D]
  exact ⟨J_neg h hM (hm.trans (hq.trans hq')) (show M < K by unfold K; linarith) hD.le,
    J_pos h hl (hq.trans hq') hK hb hD'.le,hn,hR⟩

end Positive
end CrossZero.Power
