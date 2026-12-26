module

public import CrossZero.BaseOpen

@[expose] public section

/-! Bounds uniform in S, including at fixed finite Q as S goes to infinity. -/
noncomputable section
open Set Filter Topology Real
namespace CrossZero.Melnikov
variable {S Q K D : ℝ}

theorem inverse_uniform (hS : 64 ≤ Q) (hu : Q ≤ S) : exp (Q/8)/4 ≤ inverse S Q := by
  let x := exp (-(Q/8))
  have hx : 0 < x := exp_pos _
  have hl : floorQ S ≤ x := exp_le_exp.mpr (by linarith)
  have he : x ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have hh : exp (Q/8)/4 = (2*x-x)*(1/(2*x)^2) := by
    unfold x
    rw [exp_neg]
    field_simp
    ring
  rw [hh]
  refine moment_lower_on (show 0 < S by linarith) hl (by linarith) (by linarith) inv_cont
    (fun r hr => by positivity) ?_
  intro r hr
  have hp := hx.trans_le hr.1
  have hv : 1 ≤ width S (V S Q) r := by
    have hat := log_le_log hx hr.1
    unfold x at hat
    rw [log_exp] at hat
    have hb := V_upper (show 1 < S by linarith) r
    have hh' := V_large hS hu
    have hr' := hr.2
    apply (Real.le_sqrt zero_le_one (by linarith)).mpr
    norm_num
    linarith
  rw [density]
  calc
    _ ≤ 1/r^2 := one_div_le_one_div_of_le (sq_pos_of_pos hp) (pow_le_pow_left₀ hp.le hr.2 2)
    _ = 1/r*1/r := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hv (by positivity)) hp.le


lemma mass_uniform (hQ : 64 ≤ Q) (hu : Q ≤ S) : 1/1024 ≤ mass S Q := by
  have hp : 0 < Q := by linarith
  have hl : 1 ≤ √(2*Q) := (Real.le_sqrt zero_le_one (by linarith)).mpr (by linarith)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  exact (show Q^2*(1/1024) ≤ Q^2/1024*√(2*Q) by
    linarith [mul_le_mul_of_nonneg_left hl (sq_nonneg Q)]).trans
      ((second_lower hQ hu).trans (second_upper hQ hu))

lemma high_negative (hD : 0 < D) :
    ∀ᶠ Q in atTop, ∀ S : ℝ, Q ≤ S → second S Q < D * inverse S Q := by
  have ht : Tendsto (fun S : ℝ => S/8) atTop atTop := tendsto_id.atTop_div_const (by norm_num)
  have he : Tendsto (fun S : ℝ => 8*S^4 * exp (-(S/8))) atTop (𝓝 0) := by
    have h := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp ht).const_mul ((8:ℝ)*8^4)
    rw [mul_zero] at h
    exact h.congr' (Eventually.of_forall fun S => by simp only [Function.comp_apply]; ring)
  filter_upwards [eventually_ge_atTop (64:ℝ),he.eventually (gt_mem_nhds hD)] with Q hQ ha S hu
  have hp : 0 < Q := by linarith
  have hm : mass S Q ≤ Q*(2*Q) := by
    refine (mass_bound hQ hu).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact sqrt_le_iff.mpr ⟨hp.le,by nlinarith⟩
  have hs := (second_upper hQ hu).trans (mul_le_mul_of_nonneg_left hm (sq_nonneg Q))
  calc
    _ ≤ 2*Q^4 := hs.trans_eq (by ring)
    _ = 8*Q^4 * exp (-(Q/8)) * (exp (Q/8)/4) := by rw [exp_neg]; field_simp; ring
    _ < D*(exp (Q/8)/4) := mul_lt_mul_of_pos_right ha (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left (inverse_uniform hQ hu) hD.le

theorem three_uniform {M : ℝ} (hM : 64 ≤ M) :
    ∃ K D L R : ℝ, M < L ∧ L < R ∧ 0 < D ∧
      ∀ S : ℝ, R ≤ S → J S K D M ≤ -(1/1024) ∧ 1/1024 ≤ J S K D L ∧
        J S K D R ≤ -(1/1024) := by
  let K := M^2+1
  have hK : 1 ≤ K := by unfold K; linarith [sq_nonneg M]
  obtain ⟨L,hL⟩ := exists_gt (max M (2048*(K+2)))
  have h₁ := (le_max_left _ _).trans_lt hL
  have h₂ := (le_max_right _ _).trans_lt hL
  have hl := hM.trans h₁.le
  obtain ⟨R,hr,hs⟩ := ((eventually_gt_atTop L).and (high_negative (floor_pos L))).exists
  refine ⟨K,floorQ L,L,R,h₁,hr,floor_pos _,fun S hS => ?_⟩
  have hp : 0 < S := by linarith
  have hu := (h₁.trans hr).le.trans hS
  have hv := hr.le.trans hS
  have hw := hl.trans hr.le
  rw [J_eq hp,J_eq hp,J_eq hp]
  refine ⟨?_,?_,?_⟩
  · unfold K
    linarith [second_upper hM hu,mass_uniform hM hu,
      mul_nonneg (floor_pos L).le (inverse_nonneg hM hu)]
  · have hh := J_pos hl hv (show 0 ≤ K+1 by linarith) (by linarith) (le_refl (floorQ L))
    rw [J_eq hp] at hh
    linarith [mass_uniform hl hv]
  linarith [hs S hS,mass_uniform hw hS,le_mul_of_one_le_left
    (show 0 ≤ mass S R from (positive_mass hw hS).le) hK]

theorem bSlope_zero (hQ : 64 ≤ Q) : (0:Params).bSlope Q < 0 := by
  have ht : Tendsto (fun S => (ref S).bSlope Q) atTop (𝓝 ((0:Params).bSlope Q)) := by
    have hh := (Base.open_zero hQ).bSlope_cont.tendsto.comp
      (ref_tendsto.prodMk_nhds (tendsto_const_nhds (x := Q)))
    simpa only [Function.comp_def] using hh
  obtain ⟨a,ha,hs⟩ := Base.scale_limit hQ
  suffices (0:Params).bSlope Q ≤ a*(1/1024) by linarith
  refine le_of_tendsto_of_tendsto ht (hs.mul_const (1/1024)) ?_
  filter_upwards [eventually_gt_atTop Q] with S hu
  have ho := ref_open hQ hu
  have he := Params.openTurn.bSlope_eq (p := ref S) (y := 0) ho
  have hd := (Params.openTurn.family_smooth (p := ref S) (y := 0) ho).yderiv
  have hm := split_variation hQ hu 0 1 0
  have he' : split S Q 0 1 0 = fun b => (ref S).family (Q,b) := by
    funext b
    simp [split,perturb,ref,Params.family,Params.withB,Params.B,Params.k,Params.α,Params.δ]
  rw [he',show damp 0 1 0 = fun _ => 1 from by funext; simp [damp]] at hm
  exact (he.trans (hd.unique hm)).trans_le
    (mul_le_mul_of_nonpos_left (mass_uniform hQ hu.le) (scale_neg hQ hu).le)

theorem zero_regularB {l r : ℝ} (hl : 64 ≤ l) : (0:Params).RegularB l r :=
  fun _ ht => ⟨Base.open_zero (hl.trans ht.1),(bSlope_zero (hl.trans ht.1)).ne⟩

end CrossZero.Melnikov
