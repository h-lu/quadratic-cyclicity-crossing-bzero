module

public import CrossZero.UpperSheet
public import CrossZero.Separable

@[expose] public section

/-! The condition B > Bstar(k) places the upper saddle strictly
below the lower limiting energy when that limiting energy is finite. -/
noncomputable section
open Set Filter Topology Real
namespace CrossZero.Power.Upper

variable {B k d c U M : ℝ}

def top (k : ℝ) := (-k*q₀ k)⁻¹

lemma top_pos (hk : k < 0) : 0 < top k :=
  inv_pos.mpr (mul_pos (neg_pos.mpr hk) (q₀_pos k))

lemma top_tendsto : Tendsto top (𝓝[<] 0) atTop := by
  have hc : ContinuousAt (fun k => -k*q₀ k) 0 := by unfold q₀; fun_prop (disch := norm_num)
  have ht : Tendsto (fun k => -k*q₀ k) (𝓝[<] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 0)))
    filter_upwards [self_mem_nhdsWithin] with k hk
    exact mul_pos (neg_pos.mpr hk) (q₀_pos k)
  exact tendsto_inv_nhdsGT_zero.comp ht

lemma c_top (hk : k < 0) (hm : 0 < 1+4*k) : Melnikov.c (top k) = -k := by
  have hp := q₀_pos k
  have hn := hk.ne
  rw [Melnikov.c,top]
  field_simp
  linarith [q₀_identity hm.le]

lemma star_top (hk : k < 0) (hm : 0 < 1+4*k) :
    Bstar k * (top k - 2) = -1 := by
  have hp := q₀_pos k
  have hn := hk.ne
  rw [top]
  field_simp
  linarith [Bstar_identity hm]

lemma V_saddle_neg (hd : 0 < d) (hu : 0 < U) (h : d*(U-2) < 2) :
    V ⟨d,Melnikov.c U,0,U⟩ U < 0 := by
  let S : Data := ⟨d,Melnikov.c U,0,U⟩
  change V S U < 0
  rw [V,ite_eq_right (show S.d ≠ 0 from hd.ne')]
  refine mul_neg_of_pos_of_neg (W_pos S hu) ?_
  change -1/d + U/(1+d) - Melnikov.c U*U^2/(2+d) < 0
  rw [Melnikov.c,div_mul_cancel₀ _ (sq_pos_of_pos hu).ne']
  have h₁ : 0 < 1+d := by linarith
  have h₂ : 0 < 2+d := by linarith
  field_simp
  linarith

lemma V_near_zero_pos (hd : 0 < d) (c U : ℝ) :
    Tendsto (V ⟨d,c,0,U⟩) (𝓝[>] 0) (𝓝 0) := by
  let S : Data := ⟨d,c,0,U⟩
  have hc : Continuous (fun r => r^d*poly S r) :=
    (Real.continuous_rpow_const hd.le).mul (by unfold poly; fun_prop)
  have he : V S = fun r => r^d*poly S r := by
    funext r
    rw [V,ite_eq_right (show S.d ≠ 0 from hd.ne')]
    rfl
  change Tendsto (V S) _ _
  rw [he]
  simpa only [Real.zero_rpow hd.ne',zero_mul] using
    ((hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0)))

lemma V_near_zero_neg (hd : d < 0) (c U : ℝ) :
    Tendsto (V ⟨d,c,0,U⟩) (𝓝[>] 0) atTop := by
  let S : Data := ⟨d,c,0,U⟩
  have ht : Tendsto (W S) (𝓝[>] 0) atTop := by
    refine ((tendsto_rpow_atTop (neg_pos.mpr hd)).comp tendsto_inv_nhdsGT_zero).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hp : 0 < r := hr
    change r⁻¹ ^ (-d) = r ^ d
    rw [Real.inv_rpow hp.le,Real.rpow_neg hp.le,inv_inv]
  have hc : Continuous (poly S) := by unfold poly; fun_prop
  have hp : 0 < poly S 0 := by
    simp only [poly,S,zero_pow (by decide : 2 ≠ 0),zero_div,mul_zero,add_zero,sub_zero]
    exact div_pos_of_neg_of_neg (by norm_num) hd
  have he : V S = fun r => W S r*poly S r := by
    funext r
    rw [V,ite_eq_right (show S.d ≠ 0 from hd.ne)]
  change Tendsto (V S) _ _
  rw [he]
  exact ht.atTop_mul_pos hp ((hc.tendsto 0).mono_left nhdsWithin_le_nhds)

theorem floor_exists (hu : 64 ≤ U) (h : d*(U-2) < 2) :
    ∃ l ∈ Ioo (0:ℝ) (1/2), V ⟨d,Melnikov.c U,l,U⟩ U < V ⟨d,Melnikov.c U,l,U⟩ l := by
  have hs : 1 < U := by linarith
  rcases lt_trichotomy d 0 with hd|hd|hd
  · obtain ⟨l,hl,he⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1/2))).and
      ((V_near_zero_neg hd (Melnikov.c U) U).eventually
        (eventually_gt_atTop (V ⟨d,Melnikov.c U,0,U⟩ U)))).exists
    exact ⟨l,hl,he⟩
  · subst d
    refine ⟨Melnikov.floorQ U,⟨Melnikov.floor_pos U,Melnikov.floor_lt hs⟩,?_⟩
    simp only [V,ite_true]
    exact (Melnikov.V_high_upper hu le_rfl).trans_lt (Melnikov.V_floor hs)
  obtain ⟨l,hl,he⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1/2))).and
    ((V_near_zero_pos hd (Melnikov.c U) U).eventually
      (lt_mem_nhds (V_saddle_neg hd (by linarith) h)))).exists
  exact ⟨l,hl,he⟩

end CrossZero.Power.Upper
