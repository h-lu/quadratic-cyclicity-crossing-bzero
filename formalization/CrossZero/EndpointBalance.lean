module

public import CrossZero.MomentComparison

@[expose] public section

/-! The coefficient matching the limiting separatrix integral
is positive and tends to zero as the upper saddle recedes. -/
noncomputable section
open Set Filter Topology Real
namespace CrossZero.Melnikov

variable {S Q K D : ℝ}

theorem inverse_saddle (hS : 64 ≤ S) : exp (S/8)/4 ≤ inverse S S := by
  let x := exp (-(S/8))
  have hx : 0 < x := exp_pos _
  have hl : floorQ S ≤ x := exp_le_exp.mpr (by linarith)
  have he : x ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have hh : exp (S/8)/4 = (2*x-x)*(1/(2*x)^2) := by
    unfold x
    rw [exp_neg]
    field_simp
    ring
  rw [hh]
  refine moment_lower_on (show 0 < S by linarith) hl (by linarith) (by linarith) inv_cont
    (fun r hr => by positivity) ?_
  intro r hr
  have hp := hx.trans_le hr.1
  have hv : 1 ≤ width S (V S S) r := by
    have hat := log_le_log hx hr.1
    unfold x at hat
    rw [log_exp] at hat
    have hb := V_upper (show 1 < S by linarith) r
    have hh' := V_large hS le_rfl
    have hr' := hr.2
    apply (Real.le_sqrt zero_le_one (by linarith)).mpr
    norm_num
    linarith
  rw [density]
  calc
    _ ≤ 1/r^2 := one_div_le_one_div_of_le (sq_pos_of_pos hp) (pow_le_pow_left₀ hp.le hr.2 2)
    _ = 1/r*1/r := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hv (by positivity)) hp.le

def matchD (S K : ℝ) := (second S S - K*mass S S)/inverse S S

lemma inv_saddle_pos (hS : 64 ≤ S) : 0 < inverse S S :=
  (show 0 < exp (S/8)/4 by positivity).trans_le (inverse_saddle hS)

theorem match_exact (hS : 64 ≤ S) (K : ℝ) : J S K (matchD S K) S = 0 := by
  rw [J_eq (by linarith : 0 < S),matchD,div_mul_cancel₀ _ (inv_saddle_pos hS).ne',sub_self]

lemma match_pos (hS : 64 ≤ S) (hK : 0 ≤ K) (hb : 2048*K < S) : 0 < matchD S K :=
  div_pos (sub_pos.mpr (second_dominates hS le_rfl hK hb)) (inv_saddle_pos hS)

lemma match_bound (hS : 64 ≤ S) (hK : 0 ≤ K) :
    matchD S K ≤ 8*S^4 * exp (-(S/8)) := by
  have hp : 0 < S := by linarith
  have hm : mass S S ≤ S*(2*S) := by
    refine (mass_bound hS le_rfl).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact sqrt_le_iff.mpr ⟨hp.le,by nlinarith⟩
  have hs : second S S ≤ 2*S^4 := (second_upper hS le_rfl).trans
    ((mul_le_mul_of_nonneg_left hm (sq_nonneg S)).trans_eq (by ring))
  have hm' : 0 < mass S S := positive_mass hS le_rfl
  rw [matchD,div_le_iff₀ (inv_saddle_pos hS)]
  calc
    _ ≤ 2*S^4 := (sub_le_self _ (mul_nonneg hK hm'.le)).trans hs
    _ = 8*S^4 * exp (-(S/8)) * (exp (S/8)/4) := by rw [exp_neg]; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (inverse_saddle hS) (by positivity)

theorem match_tendsto (hK : 0 ≤ K) : Tendsto (fun S => matchD S K) atTop (𝓝 0) := by
  have ht : Tendsto (fun S : ℝ => S/8) atTop atTop := tendsto_id.atTop_div_const (by norm_num)
  have he : Tendsto (fun S : ℝ => 8*S^4 * exp (-(S/8))) atTop (𝓝 0) := by
    have h := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp ht).const_mul ((8:ℝ)*8^4)
    rw [mul_zero] at h
    exact h.congr' (Eventually.of_forall fun S => by simp only [Function.comp_apply]; ring)
  refine squeeze_zero' ?_ ?_ he
  · filter_upwards [eventually_ge_atTop 64,eventually_gt_atTop (2048*K)] with S hS hb
    exact (match_pos hS hK hb).le
  exact (eventually_ge_atTop 64).mono fun _ h => match_bound h hK

lemma J_neg (hQ : 64 ≤ Q) (hu : Q ≤ S) (hK : Q^2 < K) (hD : 0 ≤ D) :
    J S K D Q < 0 := by
  rw [J_eq (show 0 < S by linarith)]
  have hp : 0 < mass S Q := positive_mass hQ hu
  linarith [second_upper hQ hu,mul_lt_mul_of_pos_right hK hp,mul_nonneg hD (inverse_nonneg hQ hu)]

lemma J_pos (hQ : 64 ≤ Q) (hu : Q ≤ S) (hK : 0 ≤ K) (hk : 2048*(K+1) < Q)
    (hD : D ≤ floorQ Q) : 0 < J S K D Q := by
  rw [J_eq (show 0 < S by linarith)]
  have h₁ := second_dominates hQ hu (show 0 ≤ K+1 by linarith) hk
  have h₂ : D * inverse S Q ≤ mass S Q :=
    (mul_le_mul_of_nonneg_right hD (inverse_nonneg hQ hu)).trans
      ((mul_le_mul_of_nonneg_left (inverse_upper hQ hu) (floor_pos Q).le).trans_eq
        (by have := floor_pos Q; field_simp))
  linarith

end CrossZero.Melnikov
