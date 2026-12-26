module

public import CrossZero.ProjectedReduction
public import CrossZero.ProjectionCount

@[expose] public section

/-! Choose two finite, high, regular test heights. Their strict
signs persist on an entire interval of normalized drifts. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.Mixed
open Melnikov
variable {K D Q L R M d ε : ℝ} {x : Space}

lemma model_near (K D : ℝ) :
    Tendsto (fun z : Space × ℝ => chart K z.2 z.1) (𝓝 (0,D)) (𝓝 0) := by
  have hh : ContinuousAt (fun z : Space × ℝ => chart K z.2 z.1) (0,D) := by
    have hg : ContinuousAt (fun z : Space × ℝ => gain z.1.1) (0,D) :=
      gain_smooth.continuousAt.comp (f := fun z : Space × ℝ => z.1.1) (x := (0,D)) (by fun_prop)
    unfold chart q₀
    fun_prop (disch := norm_num [gain_zero])
  simpa only [chart_zero] using hh.tendsto

lemma model_close (hQ : 64 ≤ Q) (K : ℝ) (he : 0 < ε) :
    ∀ᶠ z in 𝓝 ((0:Space),(0:ℝ)), 0 < z.1.2.2 → 0 < z.1.2.1 →
      |model K z.2 Q z.1 - model K 0 Q z.1| < z.1.2.2 * z.1.2.1 * ε := by
  have hc : ContDiffAt ℝ 1 (fun p : Params => p.f Q) 0 :=
    ((Base.open_zero hQ).f_joint_smooth.of_le (by simp)).comp (0:Params)
      (f := fun p => (p,Q)) (by fun_prop)
  obtain ⟨C,S,hS,hc⟩ := hc.exists_lipschitzOnWith
  have ht : Tendsto (fun z : Space × ℝ => chart K 0 z.1) (𝓝 (0,0)) (𝓝 0) := by
    have hh := (chart_smooth K 0).continuousAt.tendsto.comp
      (continuousAt_fst (p := ((0:Space),(0:ℝ)))).tendsto
    simpa only [chart_zero,Function.comp_def] using hh
  have hd : Tendsto (fun z : Space × ℝ => (C:ℝ)*|z.2|) (𝓝 (0,0)) (𝓝 0) := by
    simpa using (show ContinuousAt (fun z : Space × ℝ => (C:ℝ)*|z.2|) (0,0) by fun_prop).tendsto
  filter_upwards [(model_near K 0).eventually (eventually_mem_set.mpr hS),
    ht.eventually (eventually_mem_set.mpr hS),hd.eventually (gt_mem_nhds he)] with z hi hj hh ha hg
  have ht := hc.dist_le_mul _ hi _ hj
  rw [Real.dist_eq] at ht
  change |model K z.2 Q z.1 - model K 0 Q z.1| ≤ (C:ℝ)*dist (chart K z.2 z.1) (chart K 0 z.1) at ht
  have hh' : dist (chart K z.2 z.1) (chart K 0 z.1) = z.1.2.2 * z.1.2.1 * |z.2| := by
    simp only [chart,Prod.dist_eq,dist_self,mul_zero,Real.dist_eq,_root_.sub_zero]
    simp [abs_mul,abs_of_pos ha,abs_of_pos hg,show 0 ≤ z.1.2.2 * z.1.2.1 * |z.2| by positivity]
  rw [hh',mul_left_comm] at ht
  exact ht.trans_lt (mul_lt_mul_of_pos_left hh (mul_pos ha hg))

lemma model_factor (hQ : 64 ≤ Q) (K D : ℝ) {U : Set ℝ}
    (hu : U ∈ 𝓝 (cross (model K D Q) 0)) :
    ∀ᶠ x : Space in 𝓝 0, ∃ a ∈ U, model K D Q x = x.2.2 * x.2.1 * a := by
  have hf := axes hQ K D
  have ht := (cross_cont hf.self_of_nhds.1).eventually (eventually_mem_set.mpr hu)
  filter_upwards [hf.factor,local_rect ht] with x hx hi
  obtain ⟨r,hr,he⟩ := hx
  exact ⟨_,hi _ hr,he⟩

lemma test_heights (hM : 64 ≤ M) :
    ∃ K L : ℝ, 1 ≤ K ∧ M < L ∧ 2048*(K+1) < L ∧
      0 < cross (model K 0 M) 0 ∧ cross (model K 0 L) 0 < 0 := by
  let K := M^2+1
  have hK : 1 ≤ K := by unfold K;linarith [sq_nonneg M]
  obtain ⟨L,hL⟩ := exists_gt (max M (2048*(K+1)))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hL
  have hl := hM.trans h₁.le
  refine ⟨K,L,hK,h₁,h₂,cross_positive hM ?_,cross_negative hl ?_⟩
  · filter_upwards [eventually_ge_atTop M] with S hS
    rw [J_eq (by linarith),zero_mul,_root_.sub_zero]
    unfold K
    linarith [mass_uniform hM hS,second_upper hM hS]
  filter_upwards [eventually_ge_atTop L] with S hS
  rw [J_eq (by linarith),zero_mul,_root_.sub_zero]
  linarith [mass_uniform hl hS,second_dominates hl hS (by linarith) h₂]

end CrossZero.Mixed
