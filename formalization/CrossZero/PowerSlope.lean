module

public import CrossZero.PowerVariation

@[expose] public section

/-! The first derivative of the true shooting difference is a
positive weighted integral with a *negative* common prefactor. -/
noncomputable section
open Set Filter Topology Real
namespace CrossZero.Power

def scale (S : Data) (Q : ℝ) := -2*(ref S).FL Q / (W S ((ref S).FL Q) * force S ((ref S).FL Q))
def split (S : Data) (Q α b δ a : ℝ) := (perturb S α b δ a).f Q

variable {S : Data} {Q α b δ : ℝ}

theorem scale_neg (hQ : Band S Q) : scale S Q < 0 := by
  obtain ⟨⟨hl,hm⟩,_⟩ := arrival_spec hQ one_ne_zero
  have hp := hQ.basic.lp.trans hl
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) hp)
    (mul_pos (W_pos S hp) (hQ.basic.low hm.le))

@[simp] theorem split_zero (hQ : Band S Q) (α b δ : ℝ) :
    split S Q α b δ 0 = 0 := by
  rw [split,perturb_zero]
  exact (ref_root hQ).2.2

theorem split_variation (hQ : Band S Q) (α b δ : ℝ) :
    HasDerivAt (split S Q α b δ) (scale S Q * moment S (V S Q) (damp S α b δ)) 0 := by
  have hl := (moving_hit hQ one_ne_zero α b δ).1
  have hr := (moving_hit hQ (σ := -1) (by norm_num) α b δ).1
  refine ((hl.differentiableAt (by simp)).hasDerivAt.sub
    (hr.differentiableAt (by simp)).hasDerivAt).congr_deriv ?_
  have e : (ref S).arrival (-1) Q = (ref S).arrival 1 Q :=
    (sub_eq_zero.mp (ref_root hQ).2.2).symm
  have h₁ := arrival_variation hQ (σ := 1) (by norm_num) α b δ
  have h₂ := arrival_variation hQ (σ := -1) (by norm_num) α b δ
  rw [e] at h₂
  obtain ⟨⟨hlo,hhi⟩,_⟩ := arrival_spec hQ one_ne_zero
  have hp := hQ.basic.lp.trans hlo
  have hf := hQ.basic.low hhi.le
  have hw := W_pos S hp
  unfold scale Params.FL
  field_simp at h₁ h₂ ⊢
  linarith

/-- The sign for a positive common perturbation scale. -/
theorem split_sign (hQ : Band S Q)
    (hne : moment S (V S Q) (damp S α b δ) ≠ 0) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), split S Q α b δ a * moment S (V S Q) (damp S α b δ) < 0 := by
  have hd := (split_variation hQ α b δ).mul_const (moment S (V S Q) (damp S α b δ))
  have hs := (Chords.signs_of_deriv_neg hd (by
    rw [mul_assoc,← sq]
    exact mul_neg_of_neg_of_pos (scale_neg hQ) (sq_pos_of_ne_zero hne))).2
  simpa only [split_zero hQ,zero_mul] using hs

lemma positive_mass (hQ : Band S Q) : 0 < moment S (V S Q) (fun _ => 1) := by
  have hL := hQ.basic.lp
  have h₁ := hQ.basic.lt
  have h₂ := hQ.large
  have h₃ := hQ.upper
  have hc : ContinuousOn (density S (V S Q) (fun _ => 1)) (Icc S.l S.U) :=
    (density_continuous S (V S Q) continuousOn_const).mono (fun _ h => hL.trans_le h.1)
  have hw : 0 < width S (V S Q) 1 :=
    (width_pos one_pos).mpr (by
      linarith [hQ.middle (r := 1) (by norm_num) (by norm_num),W_pos S one_pos])
  refine intervalIntegral.integral_pos (by linarith : S.l < S.U) hc ?_ ?_
  · intro r hr
    exact div_nonneg (mul_nonneg (mul_nonneg (W_pos S (hL.trans hr.1)).le zero_le_one)
      (width_nonneg _ _ _)) (hL.trans hr.1).le
  · exact ⟨1,⟨by linarith,by linarith⟩,by simpa [density,W] using hw⟩

theorem b_transverse (hQ : Band S Q) :
    deriv (fun b => Params.f (-S.d/2,-S.c,0,b,0) Q) 0 < 0 := by
  have h := split_variation hQ 0 1 0
  have he : split S Q 0 1 0 = fun b => Params.f (-S.d/2,-S.c,0,b,0) Q := by
    funext b
    simp [split,perturb]
  have hd : damp S 0 1 0 = fun _ => 1 := by funext; simp [damp]
  rw [he,hd] at h
  rw [h.deriv]
  exact mul_neg_of_neg_of_pos (scale_neg hQ) (positive_mass hQ)

end CrossZero.Power
