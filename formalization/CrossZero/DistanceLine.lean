module

public import CrossZero.DistanceMain

@[expose] public section

/-! Uniform comparison at moving heights q = c/h. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Distance

variable {c θ A Q : ℝ} {p : Params} {S : Orbit} {z : Plane}

lemma upper_slope (m A : ℝ) (hc : 0 < c) (ht : 0 < θ) :
    ∀ᶠ p : Params in 𝓝 0, Realization.Row p → ∀ w : Plane,
      c/scale p ≤ q w → line (scale p) m w = A →
      2*θ ≤ mainTerm p (scale p) m A (scale p^2*q w) → 0 < slope p (scale p) m w := by
  filter_upwards [lower_B,(offset_limit m A).eventually (lt_mem_nhds (neg_neg_of_pos ht)),
    (rest_limit m A (-2)).eventually (lt_mem_nhds (mul_neg_of_neg_of_pos (neg_neg_of_pos hc) ht))] with p hb hd hr hp w hu he hg
  have hh := scale_pos hp
  exact slope_pos hh he hc (by rw [mul_comm]; exact (div_le_iff₀ hh).mp hu)
    ht (hb hp).le hd hr hg

lemma lower_slope (A : ℝ) (hc : 0 < c) (ht : 0 < θ) :
    ∀ᶠ p : Params in 𝓝 0, Realization.Row p → p.B ≤ 0 → ∀ w : Plane,
      c/scale p ≤ q w → line (scale p) (-1) w = A →
      mainTerm p (scale p) (-1) A (scale p^2*q w) ≤ -2*θ → slope p (scale p) (-1) w < 0 := by
  filter_upwards [(offset_limit (-1) A).eventually (gt_mem_nhds ht),
    (rest_limit (-1) A 0).eventually (gt_mem_nhds (mul_pos hc ht))]
    with p hd hr hp hb w hu he hg
  have hh := scale_pos hp
  exact slope_neg hh he hc (by rw [mul_comm]; exact (div_le_iff₀ hh).mp hu)
    ht hb hd hr hg

lemma scaled_top : Tendsto (fun x : Params × ℝ =>
    scale x.1 * (upperTurn x.1.δ x.2).1) ((𝓝 0) ×ˢ atTop) (𝓝 0) := by
  have ht : Tendsto (fun p : Params => p.δ) (𝓝 0) (𝓝 0) := by
    exact continuousAt_snd.snd.snd.snd.tendsto
  have hd := (ht.comp (tendsto_fst (g := (atTop : Filter ℝ)))).neg
  have hn := (scale_limit.comp (tendsto_fst (g := (atTop : Filter ℝ)))).mul
    (hd.mul (tendsto_inv_atTop_zero.comp tendsto_snd))
  simpa only [Function.comp_def,upperTurn,div_eq_mul_inv,zero_mul] using hn

lemma Probe.v_level (hz : Probe p S Q (c/scale p) z) (_hp : Realization.Row p) :
    scale p^2*q z = c*scale p := by
  rw [hz.level]
  field_simp [scale_pos _hp]

lemma Probe.v_pos (hp : Realization.Row p) (hc : 0 < c) (hu : c/scale p ≤ q z) :
    0 ≤ scale p^2*q z :=
  mul_nonneg (sq_nonneg _) ((div_pos hc (scale_pos hp)).le.trans hu)

end CrossZero.Distance
