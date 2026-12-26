module

public import CrossZero.RadiusLinear

@[expose] public section

/-! Analytic reversibility of the coefficient chart. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Radius

theorem inverse {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {F : E → E} {x y : E} (hy : F x = y)
    (hc : ContDiffAt ℝ ω F x) (hi : ∀ v, fderiv ℝ F x v = 0 → v = 0) :
    ∃ G : E → E, ContDiffAt ℝ ω G y ∧ G y = x ∧
      (∀ᶠ u in 𝓝 x, G (F u) = u) ∧ (∀ᶠ w in 𝓝 y, F (G w) = w) := by
  subst y
  let L := (fderiv ℝ F x).toLinearMap
  have hj : Function.Injective L := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr hi)
  let e := (LinearEquiv.ofBijective L ⟨hj,LinearMap.injective_iff_surjective.mp hj⟩).toContinuousLinearEquiv
  have hn : (ω : ℕ∞ω) ≠ 0 := by simp
  have hd : HasFDerivAt F (e : E →L[ℝ] E) x := (hc.differentiableAt hn).hasFDerivAt
  have hs := hc.hasStrictFDerivAt hd hn
  exact ⟨hc.localInverse hd hn,hc.to_localInverse hd hn,hs.eventually_left_inverse.self_of_nhds,
    hs.eventually_left_inverse,hs.eventually_right_inverse⟩

theorem exists_chart : ∃ G : QuadField → QuadField, ContDiffAt ℝ ω G (X_B 0) ∧
    G (X_B 0) = 0 ∧ (∀ᶠ u in 𝓝 0, G (build u) = u) ∧
      (∀ᶠ X in 𝓝 (X_B 0), build (G X) = X) :=
  inverse build_zero contDiff_build.contDiffAt trivial_kernel

def chart := Classical.choose exists_chart

lemma chart_smooth : ContDiffAt ℝ ω chart (X_B 0) := exists_chart.choose_spec.1

@[simp] lemma chart_zero : chart (X_B 0) = 0 := exists_chart.choose_spec.2.1

lemma chart_build : ∀ᶠ u in 𝓝 0, chart (build u) = u := exists_chart.choose_spec.2.2.1

lemma build_chart : ∀ᶠ X in 𝓝 (X_B 0), build (chart X) = X := exists_chart.choose_spec.2.2.2

lemma chart_tendsto : Tendsto chart (𝓝 (X_B 0)) (𝓝 0) := by
  simpa using chart_smooth.continuousAt.tendsto

lemma chart_reflect : ∀ᶠ X in 𝓝 (X_B 0), chart (reflect X) = reflect (chart X) := by
  have ht : Tendsto reflect (𝓝 0) (𝓝 0) := by
    simpa using continuous_reflect.continuousAt (x := 0) |>.tendsto
  filter_upwards [build_chart, (ht.comp chart_tendsto).eventually chart_build] with X h he
  rw [← h, reflect_build]
  simp only [h]
  exact he

lemma chart_linear (v : QuadField) : linear (fderiv ℝ chart (X_B 0) v) = v := by
  have h := ((contDiff_build (j := 1)).differentiable one_ne_zero (chart (X_B 0))).hasFDerivAt.comp
    (X_B 0) (chart_smooth.differentiableAt (by simp)).hasFDerivAt
  have he : build ∘ chart =ᶠ[𝓝 (X_B 0)] id := build_chart
  have hd := (h.congr_of_eventuallyEq he.symm).unique (hasFDerivAt_id (𝕜 := ℝ) (X_B 0))
  simpa [differential] using DFunLike.congr_fun hd v

lemma chart_principal (v : QuadField) : (fderiv ℝ chart (X_B 0) v).p20 = v.p20 ∧
    (fderiv ℝ chart (X_B 0) v).p02 = v.p02 := by
  constructor
  · simpa [linear] using congrArg QuadField.p20 (chart_linear v)
  · simpa [linear] using congrArg QuadField.p02 (chart_linear v)

end CrossZero.Radius
