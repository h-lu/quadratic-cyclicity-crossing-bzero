module

public import CrossZero.VariationIdentity

@[expose] public section

/-! The first derivative of the true shooting difference is a
positive weighted integral with a *negative* common prefactor. -/
noncomputable section
open Set Filter Topology Real
namespace CrossZero.Melnikov

def scale (S Q : ℝ) := -2*(ref S).FL Q / force S ((ref S).FL Q)
def split (S Q α b δ a : ℝ) := (perturb S α b δ a).f Q

variable {S Q α b δ : ℝ}

theorem scale_neg (hQ : 64 ≤ Q) (hu : Q < S) : scale S Q < 0 := by
  obtain ⟨⟨hl,hm⟩,_⟩ := arrival_spec hQ hu one_ne_zero
  have hp := (exp_pos _).trans hl
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) hp)
    (low_force (by linarith) hm.le)

@[simp] theorem split_zero (hQ : 64 ≤ Q) (hu : Q < S) (α b δ : ℝ) :
    split S Q α b δ 0 = 0 := by
  rw [split,perturb_zero]
  exact (ref_root hQ hu).2.2

theorem split_variation (hQ : 64 ≤ Q) (hu : Q < S) (α b δ : ℝ) :
    HasDerivAt (split S Q α b δ) (scale S Q * moment S (V S Q) (damp α b δ)) 0 := by
  have hl := (moving_hit hQ hu one_ne_zero α b δ).1
  have hr := (moving_hit hQ hu (σ := -1) (by norm_num) α b δ).1
  refine ((hl.differentiableAt (by simp)).hasDerivAt.sub
    (hr.differentiableAt (by simp)).hasDerivAt).congr_deriv ?_
  have e : (ref S).arrival (-1) Q = (ref S).arrival 1 Q :=
    (sub_eq_zero.mp (ref_root hQ hu).2.2).symm
  have h₁ := arrival_variation hQ hu (σ := 1) (by norm_num) α b δ
  have h₂ := arrival_variation hQ hu (σ := -1) (by norm_num) α b δ
  rw [e] at h₂
  obtain ⟨⟨hlo,hhi⟩,_⟩ := arrival_spec hQ hu one_ne_zero
  have hp := (exp_pos _).trans hlo
  have hf := low_force (show 1 < S by linarith) hhi.le
  unfold scale Params.FL
  field_simp at h₁ h₂ ⊢
  linarith

/-- The sign for a positive common perturbation scale. -/
theorem split_sign (hQ : 64 ≤ Q) (hu : Q < S)
    (hne : moment S (V S Q) (damp α b δ) ≠ 0) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), split S Q α b δ a * moment S (V S Q) (damp α b δ) < 0 := by
  have hd := (split_variation hQ hu α b δ).mul_const (moment S (V S Q) (damp α b δ))
  have hs := (Chords.signs_of_deriv_neg hd (by
    rw [mul_assoc,← sq]
    exact mul_neg_of_neg_of_pos (scale_neg hQ hu) (sq_pos_of_ne_zero hne))).2
  simpa only [split_zero hQ hu,zero_mul] using hs

lemma positive_mass (hQ : 64 ≤ Q) (hu : Q ≤ S) :
    0 < moment S (V S Q) (fun _ => 1) := by
  have hS : 1 < S := by linarith
  have hL : 0 < floorQ S := exp_pos _
  have h₁ := floor_lt hS
  have hc : ContinuousOn (density S (V S Q) (fun _ => 1)) (Icc (floorQ S) S) :=
    (density_continuous S (V S Q) continuousOn_const).mono (fun _ h => hL.trans_le h.1)
  have hw : 0 < width S (V S Q) 1 :=
    width_pos.mpr ((V_middle hS (show 1/2 ≤ (1:ℝ) by norm_num) (by norm_num)).trans_lt (by linarith [V_high hQ hu]))
  refine intervalIntegral.integral_pos (by linarith : floorQ S < S)
    hc ?_ ?_
  · intro r hr
    exact div_nonneg (mul_nonneg zero_le_one (width_nonneg _ _ _)) (hL.trans hr.1).le
  · exact ⟨1,⟨by linarith,by linarith⟩,by simpa [density] using hw⟩

theorem b_transverse (hQ : 64 ≤ Q) (hu : Q < S) :
    deriv (fun b => Params.f (0,-c S,0,b,0) Q) 0 < 0 := by
  have h := split_variation hQ hu 0 1 0
  have he : split S Q 0 1 0 = fun b => Params.f (0,-c S,0,b,0) Q := by
    funext b
    simp [split,perturb]
  have hd : damp 0 1 0 = fun _ => 1 := by funext; simp [damp]
  rw [he,hd] at h
  rw [h.deriv]
  exact mul_neg_of_neg_of_pos (scale_neg hQ hu) (positive_mass hQ hu.le)

end CrossZero.Melnikov
