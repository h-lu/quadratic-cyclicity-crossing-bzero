module

public import CrossZero.ActionSplit

@[expose] public section

/-! The substitution s = r/u in the quadratic action. This is
an equality of definite integrals. Positivity of all denominators
will be checked separately for each asymptotic use. -/
noncomputable section
open Set Filter Topology MeasureTheory
namespace CrossZero.Horizontal
variable {r t u l y : ℝ} {p : Settings}

def dual (p : Settings) (t : ℝ) := 1-p.b*t+p.g*t^2
def inverseRate (p : Settings) (t : ℝ) := t/dual p t
def initial (p : Settings) (t : ℝ) := ∫ s in (0:ℝ)..t, inverseRate p s

lemma dual_eq (p : Settings) (r : ℝ) (hu : 0 < u) :
    dual p (r/u) = quadratic (p.stretch r) u / u^2 := by
  simp only [dual,quadratic,Settings.stretch_b,Settings.stretch_g]
  field_simp

lemma inverseRate_eq (p : Settings) (r : ℝ) (hu : 0 < u) :
    inverseRate p (r/u)*(-r/u^2) = -pureRate r (p.stretch r) u := by
  rw [inverseRate,dual_eq p r hu,pureRate]
  by_cases h : quadratic (p.stretch r) u = 0
  · simp [h]
  field_simp

lemma inverse_interval (p : Settings) (hr : 0 < r) (hl : l ∈ Ioc (0:ℝ) 1) :
    pureAction r (p.stretch r) l = ∫ s in r..r/l, inverseRate p s := by
  let f (u : ℝ) := r/u
  let f' (u : ℝ) := -r/u^2
  have hc : ContinuousOn f (uIcc l 1) := by
    rw [uIcc_of_le hl.2]
    exact fun t ht => (continuousAt_const.div continuousAt_id
      (hl.1.trans_le ht.1).ne').continuousWithinAt
  have hd (t) (ht : t ∈ Ioo (min l 1) (max l 1)) : HasDerivAt f (f' t) t := by
    rw [min_eq_left hl.2] at ht
    exact ((hasDerivAt_const t r).div (hasDerivAt_id' t) (hl.1.trans ht.1).ne').congr_deriv
      (by simp [f'])
  have hs (t) (_ : t ∈ Ioo (min l 1) (max l 1)) : f' t ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le) (sq_nonneg _)
  have hh := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
    (g := inverseRate p) hc hd hs
  have he : EqOn (fun t => (inverseRate p ∘ f) t * f' t)
      (fun t => -pureRate r (p.stretch r) t) (uIcc l 1) := by
    rw [uIcc_of_le hl.2]
    exact fun t ht => inverseRate_eq p r (hl.1.trans_le ht.1)
  rw [intervalIntegral.integral_congr he,intervalIntegral.integral_neg,
    intervalIntegral.integral_symm (f 1) (f l),neg_inj] at hh
  simpa only [pureAction,f,div_one] using hh

lemma action_variable (p : Settings) (hr : 0 < r) (hy : 0 < y) (hl : r*y ≤ 1) :
    pureAction r (p.stretch r) (r*y) = ∫ s in r..1/y, inverseRate p s := by
  rw [inverse_interval p hr ⟨mul_pos hr hy,hl⟩,div_mul_eq_div_div,div_self hr.ne']

lemma inverse_c (hp : ∀ s ∈ Icc (0:ℝ) t, 0 < dual p s) :
    ContinuousOn (inverseRate p) (Icc 0 t) :=
  fun s hs => (continuousAt_id.div (show ContinuousAt (dual p) s by
    unfold dual;fun_prop) (hp _ hs).ne').continuousWithinAt

lemma initial_action (hr : 0 < r) (hy : 0 < y) (hl : r*y ≤ 1)
    (hp : ∀ s ∈ Icc (0:ℝ) (1/y), 0 < dual p s) :
    pureAction r (p.stretch r) (r*y) = initial p (1/y)-initial p r := by
  have hs : r ≤ 1/y := (le_div_iff₀ hy).mpr hl
  rw [action_variable p hr hy hl,initial,initial,eq_sub_iff_add_eq,add_comm]
  exact intervalIntegral.integral_add_adjacent_intervals
    (((inverse_c hp).mono (Icc_subset_Icc_right hs)).intervalIntegrable_of_Icc hr.le)
    (((inverse_c hp).mono (Icc_subset_Icc_left hr.le)).intervalIntegrable_of_Icc hs)

end CrossZero.Horizontal
