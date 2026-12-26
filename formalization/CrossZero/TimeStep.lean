module

public import CrossZero.UniformTrack

@[expose] public section

/-! Produce the graph transform from an actual finite-time ODE map. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Fiber
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ} {R T ε : ℝ} {b : Base E} {W : ℝ × E × F → E × F}

def baseMap (Y : E × F → E × F) (T : ℝ) (z : E × F) := (track Y (T+1) z T).1

def remMap (Y : E × F → E × F) (T : ℝ) (z : E × F) :=
  z.2 - Real.exp (-T) • (track Y (T+1) z T).2

lemma choose_time (n : ℕ) : ∃ T : ℝ, 0 < T ∧ 6*Real.exp (-T)*2^n < 1 := by
  have h : Tendsto (fun t : ℝ => 6*Real.exp (-t)*2^n) atTop (𝓝 0) := by
    simpa using (((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul 6).mul_const
      ((2:ℝ)^n))
  exact ((eventually_gt_atTop 0).and (h.eventually (gt_mem_nhds zero_lt_one))).exists

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
namespace Family
variable (h : Family b W n R)
include h

lemma near_base (ht : 0 < T) : ∀ᶠ a in 𝓝 (0:ℝ),
    Near (baseMap (fieldAt W a) T) ((b.A T).comp (ContinuousLinearMap.fst ℝ E F))
      n (Real.exp (T+1)*R) 1 := by
  have hT : T ∈ Icc (0:ℝ) (T+1) := ⟨ht.le,by linarith⟩
  exact near_linear (f := fun q => (point W (T+1) T q).1) (fun z => (h.at_zero hT z).fst)
    (fun z => congrArg Prod.fst (h.zero_eval hT z))
    (fun a z hz => congrArg Prod.fst (h.large_eval hT a z hz)) zero_lt_one

lemma near_rem (ht : 0 < T) (he : 0 < ε) : ∀ᶠ a in 𝓝 (0:ℝ),
    Near (remMap (fieldAt W a) T) 0 n (Real.exp (T+1)*R) ε := by
  have hT : T ∈ Icc (0:ℝ) (T+1) := ⟨ht.le,by linarith⟩
  refine near_linear (f := fun q : ℝ × E × F => q.2.2 - Real.exp (-T) • (point W (T+1) T q).2)
    (fun z => contDiffAt_snd.snd.sub (contDiffAt_const.smul (h.at_zero hT z).snd)) ?_ ?_ he
  · intro z
    simp [h.zero_eval hT,Base.path,smul_smul,← Real.exp_add]
  · intro a z hz
    simp [h.large_eval hT a z hz,Base.path,smul_smul,← Real.exp_add]

lemma step (ht : 0 < T) (hg : 6*Real.exp (-T)*2^n < 1) (he : 0 < ε) :
    ∀ᶠ a in 𝓝 (0:ℝ),
      Step (baseMap (fieldAt W a) T) (remMap (fieldAt W a) T) (Real.exp (-T)) (Real.exp (-T)) n ∧
      (∀ z, ‖remMap (fieldAt W a) T z‖ ≤ ε) ∧
      ∀ z, Runs (fieldAt W a) (T+1) z (track (fieldAt W a) (T+1) z) := by
  filter_upwards [h.near_base ht,h.near_rem ht (lt_min he (Real.exp_pos (-T))),
    h.existence (show 0 ≤ T+1 by linarith)] with a hs hk hf
  have hv (z) : ‖remMap (fieldAt W a) T z‖ ≤ ε := by
    simpa using (hk.val z).trans (min_le_left _ _)
  refine ⟨⟨hs.smooth,hk.smooth,fun z => ?_,fun z => ?_,⟨ε,he.le,hv⟩,(Real.exp_pos _).le,
    le_rfl,hg,⟨Real.exp (T+1)*R,b.A T,fun z hz => ?_⟩⟩,hv,hf⟩
  · let A := (b.A T).comp (ContinuousLinearMap.fst ℝ E F)
    have hA : ‖A‖ ≤ 1 := A.opNorm_le_bound zero_le_one fun z => by
      rw [one_mul]
      exact (b.upper z.1 T ht.le).trans (norm_fst_le _)
    refine (norm_le_norm_add_norm_sub A _).trans ?_
    rw [norm_sub_rev]
    exact (add_le_add hA (hs.der z)).trans (by norm_num)
  · simpa using (hk.der z).trans (min_le_right _ _)
  · exact ⟨hs.away z (hz.trans_le (norm_fst_le _)),hk.away z (hz.trans_le (norm_fst_le _))⟩

lemma short_bound {a : ℝ} (ht : 0 < T)
    (hf : ∀ z, Runs (fieldAt W a) (T+1) z (track (fieldAt W a) (T+1) z))
    {t : ℝ} (h₁ : t ∈ Icc (0:ℝ) 1) {u : E → F} (hu : ∀ x, ‖u x‖ ≤ ε) :
    ∃ M, ∀ x, ‖(track (fieldAt W a) (T+1) (x,u x) t).2‖ ≤ M := by
  have hT : t ∈ Icc (0:ℝ) (T+1) := ⟨h₁.1,h₁.2.trans (by linarith)⟩
  have hc : Continuous (fun z => (point W (T+1) t (a,z)).2) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    exact ((local_track (p := (a,z)) h.smooth h.global (by linarith) (hf z)).2 t hT).continuousAt.snd.comp
      (f := fun y => (a,y)) (continuousAt_const.prodMk continuousAt_id)
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0:E × F) (Real.exp (T+1)*R)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max M (Real.exp t * ε),fun x => ?_⟩
  rcases le_or_gt ‖(x,u x)‖ (Real.exp (T+1)*R) with hx|hx
  · exact (hM _ (mem_closedBall_zero_iff.mpr hx)).trans (le_max_left _ _)
  · change ‖(point W (T+1) t (a,x,u x)).2‖ ≤ _
    rw [h.large_eval hT a _ hx]
    simp only [Base.path,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (mul_le_mul_of_nonneg_left (hu x) (Real.exp_pos t).le).trans (le_max_right _ _)

end Family
end CrossZero.Fiber
