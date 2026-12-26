module

public import CrossZero.DistanceSelect

@[expose] public section

/-! Passing to the prescribed coefficient ratio while retaining the
linear estimate in the endpoint case. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Distance

open Real

lemma bound_small (v : ℝ) : Tendsto (fun d => bound d v) (𝓝[>] 0) (𝓝 0) := by
  have hc : Continuous (fun d => bound d v) := by unfold bound error A; fun_prop
  simpa [bound,error,A] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))

lemma bound_trade {v : ℝ} (hv : 0 < v) :
    Tendsto (fun d => bound d v/√d) (𝓝[>] 0) (𝓝 (1-√v)) := by
  let f := fun d : ℝ => d*√d + √d + (1-v)*√d + (√(1+d)-√v*√(1+v*d))
  have hc : Continuous f := by unfold f; fun_prop
  have ht : Tendsto f (𝓝[>] 0) (𝓝 (1-√v)) := by
    simpa [f] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with d hd
  change 0 < d at hd
  rw [eq_div_iff (sqrt_pos.mpr hd).ne',bound,error,A,A,
    sqrt_mul hd.le,sqrt_mul (mul_pos hv hd).le,sqrt_mul hv.le]
  unfold f
  linear_combination (d+2-v) * sq_sqrt hd.le

lemma bound_linear : Tendsto (fun d => bound d (budget 1)/d) (𝓝[>] 0) (𝓝 1) := by
  have ht : Tendsto (fun d : ℝ => d+1) (𝓝[>] 0) (𝓝 1) := by
    simpa using (show Continuous (fun d : ℝ => d+1) by fun_prop).continuousWithinAt
      (s := Ioi 0) (x := (0:ℝ)) |>.tendsto
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with d hd
  change 0 < d at hd
  rw [show budget 1 = 1 by norm_num [budget],bound,error_one,eq_div_iff hd.ne']
  ring

variable {Y : ℝ → QuadField} {Γ : ℝ → Fin 3 → Orbit} {r : ℝ}

lemma sample_ratio (hs : ∀ᶠ d : ℝ in 𝓝[>] 0, Sample r d (Y d) (Γ d)) :
    Tendsto (fun d => coeffDist d (Y d)/d) (𝓝[>] 0) (𝓝 r) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine tendsto_const_nhds.squeeze' (tendsto_id.mono_left nhdsWithin_le_nhds)
    (Eventually.of_forall (fun _ => dist_nonneg)) ?_
  filter_upwards [hs] with d hd
  rw [Real.dist_eq]
  exact hd.2.2.1

lemma sample_family (hs : ∀ᶠ d : ℝ in 𝓝[>] 0, Sample r d (Y d) (Γ d)) :
    Family (𝓝[>] 0) id Y Γ := by
  have h₀ : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  refine ⟨self_mem_nhdsWithin,h₀,?_,hs.mono (fun _ hd => ⟨hd.1,fun j => (hd.2.1 j).1⟩),?_⟩
  · refine (Radius.reference_limit.mono_left nhdsWithin_le_nhds).congr_dist ?_
    have he := (sample_ratio hs).mul h₀
    rw [mul_zero] at he
    refine he.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with d hd
    change 0 < d at hd
    rw [id,div_mul_cancel₀ _ hd.ne',dist_comm,coeffDist,dist_eq_norm]
  intro ε hε
  filter_upwards [hs,(bound_small (budget r)).eventually_lt_const (half_pos hε),
    chain_limit.eventually_lt_const (half_pos hε)] with d hd hb hc j
  have hp := (hd.2.1 j).1.1
  have hf := hausdorffEDist_ne_top_of_nonempty_of_bounded (hp.nonempty.image poincareEmbed)
    (chain_nonempty d) ((periodicOrbit_isCompact hp).image continuous_poincareEmbed).isBounded
    (chain_compact d).isBounded
  rw [hausdorffDist_comm] at hc
  have he := ((le_setDist d (Γ d) j).trans hd.2.2.2).trans_lt hb
  exact (hausdorffDist_triangle hf).trans_lt ((add_lt_add he hc).trans_eq (add_halves ε))

lemma Lower.squeeze {ι : Type*} {F : Filter ι} {f g : ι → ℝ} (hf : Lower F f r)
    (hg : Tendsto g F (𝓝 r)) (hh : ∀ᶠ i in F, f i ≤ g i) : Tendsto f F (𝓝 r) :=
  tendsto_order.mpr ⟨hf,fun _ hb => (hh.and (hg.eventually_lt_const hb)).mono
    (fun _ hx => hx.1.trans_lt hx.2)⟩

end CrossZero.Distance
