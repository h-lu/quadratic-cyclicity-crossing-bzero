module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import CrossZero.TimeTrack

@[expose] public section

/-! Compact perturbations of a linear system with contracting or fixed
base and one expanding block. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff NNReal
namespace CrossZero.Fiber
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

structure Base (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  D : E →L[ℝ] E
  A : ℝ → E →L[ℝ] E
  initial : ∀ x, A 0 x = x
  evolve : ∀ x t, HasDerivAt (fun r => A r x) (D (A t x)) t
  upper : ∀ x t, 0 ≤ t → ‖A t x‖ ≤ ‖x‖
  lower : ∀ x t, 0 ≤ t → ‖x‖ ≤ Real.exp t * ‖A t x‖

def still (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Base E where
  D := 0
  A _ := .id ℝ E
  initial _ := rfl
  evolve x t := hasDerivAt_const t x
  upper _ _ _ := le_rfl
  lower _ _ ht := le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp ht)

def damp (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Base (E × ℝ) where
  D := (0 : E × ℝ →L[ℝ] E).prod (-(ContinuousLinearMap.snd ℝ E ℝ))
  A t := (ContinuousLinearMap.fst ℝ E ℝ).prod (Real.exp (-t) • (ContinuousLinearMap.snd ℝ E ℝ))
  initial x := by simp
  evolve x t := by
    have hd := (hasDerivAt_const t x.1).prodMk (((hasDerivAt_id' t).neg.exp).mul_const x.2)
    simpa [mul_assoc,smul_eq_mul] using hd
  upper x t ht := by
    simp only [Prod.norm_def,ContinuousLinearMap.prod_apply,ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd',smul_apply,norm_smul,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact max_le_max le_rfl (mul_le_of_le_one_left (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)))
  lower x t ht := by
    simp only [Prod.norm_def,ContinuousLinearMap.prod_apply,ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd',smul_apply,norm_smul,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    apply max_le
    · exact le_trans (le_max_left _ _) (le_mul_of_one_le_left
        ((norm_nonneg _).trans (le_max_left _ _)) (Real.one_le_exp ht))
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.exp_pos _).le)
      rw [← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]

def Base.linear (b : Base E) (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    E × F →L[ℝ] E × F :=
  (b.D.comp (ContinuousLinearMap.fst ℝ E F)).prod (ContinuousLinearMap.snd ℝ E F)

def Base.path (b : Base E) (z : E × F) (t : ℝ) : E × F :=
  (b.A t z.1,Real.exp t • z.2)

lemma Base.path_runs (b : Base E) (z : E × F) (T : ℝ) : Runs (b.linear F) T z (b.path z) := by
  refine ⟨by simp [path,b.initial],fun t _ => ?_⟩
  exact ((b.evolve z.1 t).prodMk ((Real.hasDerivAt_exp t).smul_const z.2)).hasDerivWithinAt

lemma Base.path_lower (b : Base E) (z : E × F) {T t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖z‖ ≤ Real.exp T * ‖b.path z t‖ := by
  rw [Prod.norm_def]
  apply max_le
  · exact (b.lower z.1 t ht.1).trans (mul_le_mul (Real.exp_le_exp.mpr ht.2)
      (norm_fst_le (b.path z t)) (norm_nonneg _) (Real.exp_pos T).le)
  · have hh : ‖z.2‖ ≤ ‖(b.path z t).2‖ := by
      simp only [path,norm_smul,Real.norm_of_nonneg (Real.exp_pos t).le]
      exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp ht.1)
    exact (hh.trans (norm_snd_le _)).trans (le_mul_of_one_le_left (norm_nonneg _)
      (Real.one_le_exp (ht.1.trans ht.2)))

structure Family (b : Base E) (W : ℝ × E × F → E × F) (n : ℕ) (R : ℝ) : Prop where
  smooth : ContDiff ℝ (n+1 : ℕ) W
  origin : ∀ z, W (0,z) = b.linear F z
  outside : ∀ a z, R < ‖z‖ → W (a,z) = b.linear F z

variable {b : Base E} {W : ℝ × E × F → E × F} {n : ℕ} {R T : ℝ}
namespace Family
variable (h : Family b W n R)
include h

lemma large (a : ℝ) {z : E × F} (hz : Real.exp T * R < ‖z‖) :
    Runs (fieldAt W a) T z (b.path z) := by
  refine ⟨(b.path_runs z T).start,fun t ht => ?_⟩
  have hp : R < ‖b.path z t‖ :=
    lt_of_mul_lt_mul_left (hz.trans_le (b.path_lower z ht)) (Real.exp_pos _).le
  rw [fieldAt,h.outside _ _ hp]
  exact (b.path_runs z T).ode t ht

lemma zero (z : E × F) (T : ℝ) : Runs (fieldAt W 0) T z (b.path z) := by
  rw [show fieldAt W 0 = b.linear F from funext h.origin]
  exact b.path_runs z T

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

lemma global (a : ℝ) : Global (fieldAt W a) := by
  have hc : ContDiff ℝ (n+1 : ℕ) (fieldAt W a) :=
    h.smooth.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0:E × F) R).exists_bound_of_continuousOn
    (hc.continuous_fderiv (by simp)).continuousOn
  refine ⟨⟨max M ‖b.linear F‖,(norm_nonneg _).trans (le_max_right _ _)⟩,
    lipschitzWith_iff_norm_sub_le.mpr (lip_der (hc.differentiable (by simp)) ?_)⟩
  intro z
  rcases le_or_gt ‖z‖ R with hz|hz
  · exact (hM z (mem_closedBall_zero_iff.mpr hz)).trans (le_max_left _ _)
  · have he : fieldAt W a =ᶠ[𝓝 z] b.linear F :=
      (continuousAt_id.norm.eventually (lt_mem_nhds hz)).mono (h.outside a)
    rw [he.fderiv_eq,(b.linear F).hasFDerivAt.fderiv]
    exact le_max_right _ _

end Family
end CrossZero.Fiber
