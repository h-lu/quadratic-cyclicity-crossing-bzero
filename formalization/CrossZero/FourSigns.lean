module

public import CrossZero.SaddleDrop

@[expose] public section

/-! Four ordered regular heights with alternating Melnikov signs,
for every sufficiently distant saddle, above an arbitrary cutoff. -/
noncomputable section
open Set Filter Topology Real MeasureTheory
namespace CrossZero.Melnikov

lemma moment_continuous {S : ℝ} (hS : 1 < S) {w : ℝ → ℝ}
    (hw : ContinuousOn w (Ioi 0)) : Continuous (fun e => moment S e w) := by
  let g := fun r => max (floorQ S) r
  have hg : Continuous g := continuous_const.max continuous_id
  have hp (r) : 0 < g r := (floor_pos S).trans_le (le_max_left _ _)
  have hc : Continuous (w ∘ g) := hw.comp_continuous hg hp
  let f := fun e r => density S e w (g r)
  have hf : Continuous (Function.uncurry f) := by
    have h₁ : Continuous (fun p : ℝ × ℝ => w (g p.2)) := hc.comp continuous_snd
    have h₂ : Continuous (fun p : ℝ × ℝ => g p.2) := hg.comp continuous_snd
    have h₃ : Continuous (fun p : ℝ × ℝ => width S p.1 (g p.2)) := by
      unfold width V
      have h₄ := h₂.log (fun p => (hp p.2).ne')
      fun_prop
    exact (h₁.mul h₃).div h₂ (fun p => (hp _).ne')
  have he : (fun e => moment S e w) = fun e => ∫ r in floorQ S..S, f e r := by
    funext e
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (show floorQ S ≤ S by linarith [floor_lt hS])]
    intro r hr
    simp only [f,g,max_eq_right hr.1]
  rw [he]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf _ _

lemma J_continuous {S : ℝ} (hS : 1 < S) (K D : ℝ) : ContinuousAt (J S K D) S :=
  (moment_continuous hS (weight_cont K D)).continuousAt.comp
    (V_deriv S (show 0 < S by linarith)).continuousAt

theorem four_signs {M : ℝ} (hM : 64 ≤ M) :
    ∀ᶠ S in atTop, ∃ b δ L Q R : ℝ, M < L ∧ L < Q ∧ Q < R ∧ R < S ∧
      A S 1 b δ M < 0 ∧ 0 < A S 1 b δ L ∧ A S 1 b δ Q < 0 ∧ 0 < A S 1 b δ R := by
  let K := M^2+1
  have hK : 0 ≤ K := by unfold K; positivity
  obtain ⟨L,hL⟩ := exists_gt (max M (2048*(K+1)))
  have h₁ := (le_max_left _ _).trans_lt hL
  have h₂ := (le_max_right _ _).trans_lt hL
  have hl := hM.trans h₁.le
  filter_upwards [eventually_gt_atTop L,
    (match_tendsto hK).eventually (gt_mem_nhds (floor_pos L))] with S hS hd
  obtain ⟨Q,⟨hq,hq'⟩,D,hD,hD',hn,hp⟩ := three_signs hl hS hK h₂ hd
  have hs : 1 < S := by linarith
  obtain ⟨R,hr,hR⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT hq')).and
    (((J_continuous hs K D).eventually (lt_mem_nhds hp)).filter_mono nhdsWithin_le_nhds)).exists
  have h₀ := J_neg hM (h₁.trans hS).le (show M^2 < K by unfold K; linarith) hD.le
  have h₃ := J_pos hl hS.le hK h₂ hD'.le
  have hc := c_pos hs
  refine ⟨-1-c S*K,c S*D,L,Q,R,h₁,hq,hr.1,hr.2,?_⟩
  rw [A_eq_J hM (h₁.trans hS).le K D,A_eq_J hl hS.le K D,
    A_eq_J (hl.trans hq.le) hq'.le K D,A_eq_J (hl.trans (hq.trans hr.1).le) hr.2.le K D]
  exact ⟨mul_neg_of_pos_of_neg hc h₀,mul_pos hc h₃,mul_neg_of_pos_of_neg hc hn,mul_pos hc hR⟩

theorem saddle_realization {M : ℝ} (hM : 64 ≤ M) :
    ∀ᶠ S in atTop, ∀ P : Params → Prop, (∀ᶠ p in 𝓝 (ref S), P p) →
      ∃ p : Params, P p ∧ p.B = 0 ∧ p.k = -c S ∧ p.SimpleShots 3 M := by
  filter_upwards [four_signs hM] with S h P hp
  obtain ⟨b,δ,L,Q,R,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := h
  exact realize_three hM le_rfl h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ hp

end CrossZero.Melnikov
