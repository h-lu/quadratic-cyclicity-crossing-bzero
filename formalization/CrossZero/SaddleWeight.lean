module

public import CrossZero.SaddleWidth

@[expose] public section

/-! Add an exact differential so that the difference of two
integrals has no adverse contribution from the moving lower root. -/
noncomputable section
open Set Filter Topology Real
namespace CrossZero.Melnikov

variable {S Q K D r C R : ℝ}

def adjusted (S K D C r : ℝ) := weight K D r + C*force S r
def coef (S K D C r : ℝ) := adjusted S K D C r / r

lemma adjusted_cont (S K D C : ℝ) : ContinuousOn (adjusted S K D C) (Ioi 0) :=
  (weight_cont K D).add (continuousOn_const.mul (force_cont S).continuousOn)

lemma coef_cont (S K D C : ℝ) : ContinuousOn (coef S K D C) (Ioi 0) :=
  (adjusted_cont S K D C).div continuousOn_id (fun _ h => ne_of_gt h)

lemma J_adjusted (hQ : 64 ≤ Q) (hu : Q ≤ S) (K D C : ℝ) :
    J S K D Q = moment S (V S Q) (adjusted S K D C) := by
  have he := moment_linear (show 0 < S by linarith) (V S Q) 1 C
    (weight_cont K D) (force_cont S).continuousOn
  simp only [one_mul,force_zero hQ hu,mul_zero,add_zero] at he
  exact he.symm

lemma J_difference (hQ : 64 ≤ Q) (hu : Q < S) (K D C : ℝ) :
    J S K D S - J S K D Q =
    ∫ r in floorQ S..S, coef S K D C r * diff S Q r := by
  have hp : 0 < S := by linarith
  have hm := density_integrable S (V S S) (adjusted_cont S K D C) (floor_pos S) hp
  have hn := density_integrable S (V S Q) (adjusted_cont S K D C) (floor_pos S) hp
  rw [J_adjusted (hQ.trans hu.le) le_rfl K D C,J_adjusted hQ hu.le K D C]
  unfold moment prim
  rw [← intervalIntegral.integral_sub hm hn]
  apply intervalIntegral.integral_congr
  intro r _
  unfold density coef diff
  ring

lemma repair_lower (hS : 64 ≤ S) (hK : 0 ≤ K) (hD : 0 ≤ D) :
    ∃ C, ∀ r ∈ Icc (floorQ S) (1/2), 0 ≤ coef S K D C r := by
  let C := 2*(K+D/floorQ S)
  have hp := floor_pos S
  have hc : 0 ≤ C := by unfold C; positivity
  refine ⟨C,?_⟩
  intro r hr
  have hr' := hp.trans_le hr.1
  have h₁ := div_le_div_of_nonneg_left hD hp hr.1
  have h₂ : 1/2 ≤ force S r := by
    unfold force
    linarith [hr.2,mul_nonneg (c_pos (show 1 < S by linarith)).le (sq_nonneg r)]
  have hh := mul_le_mul_of_nonneg_left h₂ hc
  apply div_nonneg _ hr'.le
  unfold adjusted weight
  dsimp [C] at *
  linarith [sq_nonneg r]

lemma upper_positive (hS : 64 ≤ S) (hK : 2048*(K+1) < S) (hD : D ≤ 1) (C : ℝ) :
    0 < coef S K D C S := by
  have hp : 0 < S := by linarith
  have hd : D/S ≤ 1 := (div_le_one hp).mpr (by linarith)
  rw [coef,adjusted,weight,force_saddle hp,mul_zero,add_zero]
  exact div_pos (by nlinarith) hp

lemma lower_estimate {w : ℝ → ℝ} (hS : 64 ≤ S) (hR : R < S)
    (hw : ContinuousOn w (Ioi 0)) (hl : ∀ r ∈ Icc (floorQ S) (1/2), 0 ≤ w r) :
    ∃ M ≥ 0, ∀ Q, 2 ≤ Q → Q < S → ∀ r ∈ Icc (floorQ S) R,
      -(M*gap S Q) ≤ w r * diff S Q r := by
  have hc : ContinuousOn (fun r => w r*2 / width S (V S S) r) (Icc (1/2) R) := by
    intro r hr
    have hp : 0 < r := by linarith [hr.1]
    exact (((hw.continuousAt (Ioi_mem_nhds hp)).mul continuousAt_const).div
      (width_continuous hp S (V S S))
      (saddle_width_pos hS hr.1 (hr.2.trans_lt hR)).ne').continuousWithinAt
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  let M := max 0 C
  have hm : 0 ≤ M := le_max_left _ _
  refine ⟨M,hm,?_⟩
  intro Q hQ hu r hr
  have hg := gap_pos hQ hu
  have hn : -(M*gap S Q) ≤ 0 := neg_nonpos.mpr (mul_nonneg hm hg.le)
  have hd := diff_nonneg hQ hu r
  rcases le_total r (1/2) with h|h
  · exact hn.trans (mul_nonneg (hl r ⟨hr.1,h⟩) hd)
  rcases le_total 0 (w r) with hp|hp
  · exact hn.trans (mul_nonneg hp hd)
  have h₁ := hC r ⟨h,hr.2⟩
  rw [Real.norm_eq_abs,abs_le] at h₁
  have h₂ : -M ≤ w r * 2 / width S (V S S) r :=
    (neg_le_neg (le_max_right _ _)).trans h₁.1
  have hv := width_diff_upper (sub_pos.mp hg).le (saddle_width_pos hS h (hr.2.trans_lt hR))
  calc
    _ = -M * gap S Q := by ring
    _ ≤ w r * 2 / width S (V S S) r * gap S Q := mul_le_mul_of_nonneg_right h₂ hg.le
    _ = w r * (2*(V S S-V S Q)/width S (V S S) r) := by unfold gap; ring
    _ ≤ _ := mul_le_mul_of_nonpos_left hv hp

end CrossZero.Melnikov
