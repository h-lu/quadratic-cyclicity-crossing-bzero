module

public import CrossZero.ActionBound

@[expose] public section

/-! Drift error in the integrated exponent. The two endpoint
logarithms are kept explicit, including at very small m. -/
noncomputable section
open Set Filter Topology MeasureTheory
namespace CrossZero.Horizontal
variable {n : ℕ} {K : Set BasePoint} {c r u l C ρ : ℝ} {p : Settings}

def logarithms (p : Settings) (l : ℝ) :=
  Real.log (p.m+1)-Real.log l-Real.log (p.m+l)

def pureAction (r : ℝ) (p : Settings) (l : ℝ) := ∫ u in l..1, pureRate r p u

lemma integral_log (hm : 0 < p.m) (hl : l ∈ Ioc (0:ℝ) 1) :
    IntervalIntegrable (logRate p) volume l 1 ∧
    (∫ u in l..1, logRate p u) = logarithms p l := by
  have hp (t) (ht : t ∈ uIcc l 1) : 0 < t := by
    rw [uIcc_of_le hl.2] at ht
    exact hl.1.trans_le ht.1
  have hi : ContinuousOn (logRate p) (uIcc l 1) := by
    intro t ht
    exact ((continuousAt_const.div continuousAt_id (hp _ ht).ne').add
      (continuousAt_const.div (continuousAt_const.add continuousAt_id)
        (add_pos hm (hp _ ht)).ne')).continuousWithinAt
  have hd (t) (ht : t ∈ uIcc l 1) :
      HasDerivAt (fun s => Real.log s+Real.log (p.m+s)) (logRate p t) t :=
    ((hasDerivAt_id' t).log (hp _ ht).ne').add
      (((hasDerivAt_id' t).const_add p.m).log (add_pos hm (hp _ ht)).ne')
  refine ⟨hi.intervalIntegrable,?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi.intervalIntegrable,Real.log_one,
    zero_add,logarithms]
  ring

lemma pure_c (hl : l ∈ Ioc (0:ℝ) 1) (hp : ∀ t ∈ Icc l 1, 0 < quadratic p t) (r : ℝ) :
    ContinuousOn (pureRate r p) (uIcc l 1) := by
  rw [uIcc_of_le hl.2]
  intro t ht
  have hh := (mul_pos (hl.1.trans_le ht.1) (hp _ ht)).ne'
  exact (continuousAt_const.div (continuousAt_id.mul
    (show ContinuousAt (quadratic p) t by unfold quadratic;fun_prop)) hh).continuousWithinAt

namespace Chart
variable (b : Chart K n)

def errorRate (c r : ℝ) (p : Settings) (u : ℝ) :=
  (c*r)^2*b.rate c p u+(c*r)^2*logRate p u-pureRate r p u

def error (c r : ℝ) (p : Settings) (l : ℝ) :=
  (c*r)^2*b.cost c p l 1+(c*r)^2*logarithms p l-pureAction r p l

lemma error_integral (hm : 0 < p.m) (hl : l ∈ Ioc (0:ℝ) 1) (ha : allowed b c p l 1)
    (hp : ∀ t ∈ Icc l 1, 0 < quadratic p t) (r : ℝ) :
    (∫ t in l..1, b.errorRate c r p t) = b.error c r p l := by
  have hh : ContinuousOn (b.rate c p) (uIcc l 1) := by
    rw [uIcc_of_le hl.2]
    exact fun t ht => (b.rate_c hm.le (hl.1.trans_le ht.1) (ha _ ht)).continuousWithinAt
  have h1 := (hh.intervalIntegrable (μ := volume)).const_mul ((c*r)^2)
  obtain ⟨hi,he⟩ := integral_log hm hl
  have h2 := hi.const_mul ((c*r)^2)
  rw [error,pureAction,cost,← he]
  unfold errorRate
  rw [intervalIntegral.integral_sub (h1.add h2) (pure_c hl hp r).intervalIntegrable,
    intervalIntegral.integral_add h1 h2,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]

theorem uniform_error (hK : IsCompact K) (hc : 0 < c) (hρ : 0 < ρ) :
    ∃ C > 0, ∃ δ > 0, ∀ (r : ℝ) (p : Settings) (l : ℝ), 0 < p.m → p.m ≤ r →
      |p.δ| ≤ δ → l ∈ Ioc (0:ℝ) 1 → (∀ u ∈ Icc l 1, ray p u ∈ K) → Lower r ρ p l →
      allowed b c p l 1 ∧ |b.error c r p l| ≤ C * |p.δ| := by
  obtain ⟨a,ha,hb⟩ := b.correction_bound hK c
  refine ⟨2/ρ*(2/ρ)*a,by positivity,ρ/2/a,by positivity,?_⟩
  intro r p l hm hr hd hl hk hq
  have h (u) (hu : u ∈ Icc l 1) :=
    rate_bound hc hρ (hl.1.trans_le hu.1) hm hr ((le_div_iff₀ ha).mp hd)
      (hb _ (hk _ hu)) (hq _ hu)
  have hs : allowed b c p l 1 := fun u hu => (h u hu).1
  refine ⟨hs,?_⟩
  rw [← b.error_integral hm hl hs (fun u hu => lower_pos hρ (hl.1.trans_le hu.1) (hq u hu))]
  have he : ‖∫ t in l..1, b.errorRate c r p t‖ ≤ |p.δ| *(2/ρ)*(2/ρ)*a * |1-l| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    rw [uIoc_of_le hl.2] at ht
    rw [Real.norm_eq_abs]
    exact (h _ (Ioc_subset_Icc_self ht)).2
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hl.2)] at he
  refine he.trans ?_
  have hh : 1-l ≤ 1 := sub_le_self _ hl.1.le
  exact (mul_le_of_le_one_right (by positivity) hh).trans_eq (by ring)

end Chart
end CrossZero.Horizontal
