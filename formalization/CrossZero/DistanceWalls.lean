module

public import CrossZero.DistanceLine

@[expose] public section

/-! Two bounds for the actual point of the orbit at q=c/h. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Distance

variable {c A : ℝ}

lemma upper_wall (hc : 0 < c) (hA : 1 < A) :
    ∀ᶠ x in (𝓝 (0:Params)) ×ˢ (atTop : Filter ℝ), Realization.Row x.1 → x.1.regular x.2 →
      ∀ S z, Probe x.1 S x.2 (c/scale x.1) z → scale x.1*z.1 ≤ A+c*scale x.1/2 := by
  let θ := (A-1)/4
  have ht : 0 < θ := by unfold θ; linarith
  have hb : ∀ᶠ p : Params in 𝓝 0, -(A-1)/2 < p.B ∧ -1 < p.B :=
    (continuous_fst.tendsto (0:Params)).eventually
      ((lt_mem_nhds (by linarith : -(A-1)/2 < (0:ℝ))).and
        (lt_mem_nhds (by norm_num : -(1:ℝ) < 0)))
  filter_upwards [tendsto_fst.eventually (upper_slope (-1) A hc ht),
    tendsto_fst.eventually (upper_slope (1/2) A hc ht),tendsto_fst.eventually upper_k,
    tendsto_fst.eventually hb,top_cap,
    scaled_top.eventually (gt_mem_nhds (sub_pos.mpr hA))] with x h₁ h₂ hk hB hn he hp hr S z hz
  have hh := scale_pos hp
  have hpos := mul_pos hc hh
  rcases scale_cases x.1 hp.pos.le with h|h
  · have hu : scale x.1 ^ 2 * x.2 < 1 := by rw [h]; linarith [hn hr]
    have hu' : line (scale x.1) (-1) (upperTurn x.1.δ x.2) < A := by
      rw [line,q_upperTurn]
      linarith
    have hg := hz.upper hu' (by
      intro w hw hw'
      apply h₁ hp _ hw.1 hw'
      have hv := (mul_le_mul_of_nonneg_left hw.2 (sq_nonneg (scale x.1))).trans hu.le
      have hh' := falling_line hh hp.pos.le h ⟨Probe.v_pos hp hc hw.1,hv⟩ hA hB.1.le
      unfold θ; linarith)
    rw [line,hz.v_level hp] at hg
    linarith
  · have hu' : line (scale x.1) (1/2) (upperTurn x.1.δ x.2) < A := by
      rw [line,q_upperTurn]
      linarith [mul_pos (sq_pos_of_pos hh) hr.1]
    have hg := hz.upper hu' (by
      intro w hw hw'
      apply h₂ hp _ hw.1 hw'
      have hh' := rising_line hh h hB.2.le (hk hp) (Probe.v_pos hp hc hw.1) hA
      unfold θ; linarith)
    rw [line,hz.v_level hp] at hg
    linarith

lemma lower_wall (hc : 0 < c) (hA : A < 1) :
    ∀ᶠ x in (𝓝 (0:Params)) ×ˢ (atTop : Filter ℝ), Realization.Row x.1 → x.1.B ≤ 0 →
      x.1.α/scale x.1*A ≤ (1-A)/2 → 1-(1-A)/2 < scale x.1^2*x.2 →
      ∀ S z, Probe x.1 S x.2 (c/scale x.1) z → A-c*scale x.1 ≤ scale x.1*z.1 := by
  let θ := (1-A)/4
  have ht : 0 < θ := by unfold θ; linarith
  filter_upwards [tendsto_fst.eventually (lower_slope A hc ht),
    scaled_top.eventually (lt_mem_nhds (by linarith : -(1-A)/2 < 0))]
    with x h he hp hb ha hq S z hz
  have hu : A < line (scale x.1) (-1) (upperTurn x.1.δ x.2) := by
    rw [line,q_upperTurn]; linarith
  have hk : -x.1.k ≤ scale x.1^2 := by rw [scale_sq _ hp.pos.le]; exact le_max_left _ _
  have hg := hz.lower hu (by
    intro w hw hw'
    apply h hp hb _ hw.1 hw'
    have hh := falling_lower (scale_pos hp) hp.pos.le hk (Probe.v_pos hp hc hw.1) hb ha
    unfold θ; linarith)
  rw [line,hz.v_level hp] at hg
  linarith

end CrossZero.Distance
