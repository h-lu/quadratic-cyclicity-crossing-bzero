module

public import CrossZero.PositiveInverse

@[expose] public section

/-! The finite saddle can be matched using a positive inverse-moment
coefficient that tends to zero as its height tends to infinity. -/
noncomputable section
open Set Filter Topology Real
namespace CrossZero.Power.Positive

variable {t S K L : ℝ}

def matchD (t S K : ℝ) :=
  (first (data t S) S - K*mass (data t S) S)/inverse (data t S) S

lemma inverse_pos (h : small t) (hs : Large t S) : 0 < inverse (data t S) S :=
  (show 0 < S^4/4 by have := hs.pos h; positivity).trans_le (inverse_saddle h hs)

lemma match_exact (h : small t) (hs : Large t S) (K : ℝ) :
    J (data t S) K (matchD t S K) S = 0 := by
  rw [J_eq (floor_pos t (hs.pos h)) (hs.pos h),matchD,
    div_mul_cancel₀ _ (inverse_pos h hs).ne',sub_self]

lemma match_pos (h : small t) (hs : Large t S) (hk : 0 ≤ K) (hb : 8192*K/t < √S) :
    0 < matchD t S K :=
  div_pos (sub_pos.mpr (first_dominates h hs le_rfl hk hb)) (inverse_pos h hs)

lemma match_bound (h : small t) (hs : Large t S) (hk : 0 ≤ K) :
    matchD t S K ≤ 64/t * S⁻¹ := by
  have hp := hs.pos h
  have ht := h.1
  have hm : 0 ≤ mass (data t S) S := by
    exact intervalIntegral.integral_nonneg (floor_span h hs)
      (fun _ hr => density_nn ((floor_pos t hp).trans_le hr.1) zero_le_one)
  rw [matchD,div_le_iff₀ (inverse_pos h hs)]
  calc
    _ ≤ first (data t S) S := sub_le_self _ (mul_nonneg hk hm)
    _ ≤ S * (16*scale t S/t) := (first_upper h hs le_rfl).trans
      (mul_le_mul_of_nonneg_left (mass_upper h hs le_rfl) hp.le)
    _ ≤ S * (16*S/t) := by gcongr; exact scale_le h (hs.one h).le
    _ ≤ 64/t * S⁻¹ * (S^4/4) := by
      field_simp
      nlinarith [hs.one h]
    _ ≤ _ := mul_le_mul_of_nonneg_left (inverse_saddle h hs) (by positivity)

theorem balance (h : small t) (hl : Large t L) (hk : 0 ≤ K)
    (hb : 8192*(K+1)/t < √L) :
    ∀ᶠ S in atTop, L < S ∧ 0 < matchD t S K ∧ matchD t S K < floorQ t L ∧
      J (data t S) K (matchD t S K) S = 0 := by
  have ht : Tendsto (fun S : ℝ => 64/t * S⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (64/t)
  filter_upwards [eventually_gt_atTop L,ht.eventually
    (gt_mem_nhds (floor_pos t (hl.pos h)))] with S hs he
  have hh := hl.mono hs.le
  have hb' : 8192*K/t < √S := by
    refine lt_of_le_of_lt ?_ (hb.trans_le (Real.sqrt_le_sqrt hs.le))
    exact div_le_div_of_nonneg_right (by linarith) h.1.le
  exact ⟨hs,match_pos h hh hk hb',(match_bound h hh hk).trans_lt he,match_exact h hh K⟩

end CrossZero.Power.Positive
