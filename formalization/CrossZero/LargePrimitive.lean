module

public import CrossZero.LargePolynomial

@[expose] public section

/-! Exact subtraction of the common logarithm at the large scale. -/
noncomputable section
open Set Filter Topology MeasureTheory
namespace CrossZero.Horizontal
variable {p : Settings} {r t z : ℝ}

lemma subtract_initial {g : ℝ → ℝ} (hg : Continuous g) (t : ℝ) :
    (∫ s in t..1, g s) = (∫ s in (0:ℝ)..1, g s)-(∫ s in (0:ℝ)..t, g s) := by
  rw [eq_sub_iff_add_eq,add_comm]
  exact intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable _ _)
    (hg.intervalIntegrable _ _)

lemma inv_log (hz : z ∈ Ioc (0:ℝ) 1) :
    IntervalIntegrable (fun s : ℝ => 1/s) volume z 1 ∧
    (∫ s in z..1, 1/s) = -Real.log z := by
  have h (t) (ht : t ∈ uIcc z 1) : 0 < t := by
    rw [uIcc_of_le hz.2] at ht
    exact hz.1.trans_le ht.1
  have hi : ContinuousOn (fun s : ℝ => 1/s) (uIcc z 1) :=
    fun t ht => (continuousAt_const.div continuousAt_id (h _ ht).ne').continuousWithinAt
  have hd (t) (ht : t ∈ uIcc z 1) : HasDerivAt Real.log (1/t) t :=
    (hasDerivAt_id' t).log (h _ ht).ne'
  exact ⟨hi.intervalIntegrable,by rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    hi.intervalIntegrable,Real.log_one,zero_sub]⟩

lemma dual_c (hg : p.g = 1) (hb : |p.b| < 2) :
    Continuous (arcRate p) ∧ Continuous (inverseRate p) := by
  have hp (s : ℝ) : dual p s ≠ 0 := by
    rw [self_dual p hg];exact (unrestricted_pos hg hb s).ne'
  have hc : Continuous (dual p) := by unfold dual;fun_prop
  exact ⟨continuous_const.div hc hp,continuous_id.div hc hp⟩

lemma self_action (hg : p.g = 1) (hb : |p.b| < 2) (hz : z ∈ Ioc (0:ℝ) 1) :
    (∫ s in (1:ℝ)..1/z, inverseRate p s) = -Real.log z + (cap p 1-cap p z) := by
  have he : p.stretch 1 = p := by simp [Settings.stretch,Settings.m,Settings.a,Settings.b,
    Settings.g,Settings.k,Settings.δ]
  rw [← inverse_interval p zero_lt_one hz,he,pureAction]
  have hi : EqOn (pureRate 1 p)
      (fun t => 1/t+(arcRate p t-inverseRate p t)) (uIcc z 1) := by
    rw [uIcc_of_le hz.2]
    intro t ht
    have ht' := hz.1.trans_le ht.1
    have hp := (unrestricted_pos hg hb t).ne'
    change pureRate 1 p t = 1/t+(arcRate p t-inverseRate p t)
    rw [pureRate,arcRate,inverseRate,self_dual p hg]
    field_simp
    simp only [quadratic,hg]
    ring
  obtain ⟨h₁,h₂⟩ := dual_c hg hb
  obtain ⟨h₃,h₄⟩ := inv_log hz
  rw [intervalIntegral.integral_congr hi,intervalIntegral.integral_add h₃
      ((h₁.intervalIntegrable _ _).sub (h₂.intervalIntegrable _ _)),h₄,
    intervalIntegral.integral_sub (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
    subtract_initial h₁,subtract_initial h₂]
  unfold cap initial arc
  ring

lemma large_action (hg : p.g = 1) (hb : |p.b| < 2) (hr : r ∈ Ioc (0:ℝ) 1)
    (hz : z ∈ Ioc (0:ℝ) 1) :
    pureAction r (p.stretch r) (r*z) = -Real.log z+angle p-cap p z-initial p r := by
  have hc := (dual_c hg hb).2
  rw [action_variable p hr.1 hz.1 ((mul_le_of_le_one_right hr.1.le hz.2).trans hr.2),
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ 1)
      (hc.intervalIntegrable _ _),self_action hg hb hz,subtract_initial hc]
  unfold angle cap initial
  ring

end CrossZero.Horizontal
