module

public import CrossZero.DistanceSlope

@[expose] public section

/-! The signs used on the two sides of the maximum defining h. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Distance

variable {p : Params} {h A V θ : ℝ}

lemma rising_line (hh : 0 < h) (ha : h = p.α/2) (hb : -1 ≤ p.B)
    (hk : p.k < h^2/4) (hv : 0 ≤ V) (hA : 1 < A) :
    (A-1)/2 ≤ mainTerm p h (1/2) A V := by
  have hu : p.α/h = 2 := (div_eq_iff hh.ne').mpr (by linarith)
  have ht : p.k/h^2 < 1/4 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  rw [mainTerm,hu]
  have hn := mul_nonneg (show 0 ≤ (2-1/2)*(1/2)-p.k/h^2+p.B*(1/2)^2 by linarith) hv
  linarith

lemma falling_line (hh : 0 < h) (ha : 0 ≤ p.α) (hk : h^2 = -p.k)
    (hv : V ∈ Icc (0:ℝ) 1) (hA : 1 < A) (hb : -(A-1)/2 ≤ p.B) :
    (A-1)/2 ≤ mainTerm p h (-1) A V := by
  have ht : p.k/h^2 = -1 := (div_eq_iff (by positivity)).mpr (by linarith)
  rw [mainTerm,ht]
  have h₁ := mul_nonneg (div_nonneg ha hh.le) (sub_nonneg.mpr (hv.2.trans hA.le))
  have h₂ := mul_le_mul_of_nonneg_right hb hv.1
  have h₃ := mul_le_mul_of_nonneg_left hv.2 (sub_nonneg.mpr hA.le)
  linarith

lemma falling_lower (hh : 0 < h) (ha : 0 ≤ p.α) (hk : -p.k ≤ h^2)
    (hv : 0 ≤ V) (hb : p.B ≤ 0) (hs : p.α/h*A ≤ (1-A)/2) :
    mainTerm p h (-1) A V ≤ -(1-A)/2 := by
  have ht : -1 ≤ p.k/h^2 := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hg : (p.α/h- -1)* -1 - p.k/h^2 + p.B*(-1)^2 ≤ 0 := by
    linarith [div_nonneg ha hh.le]
  rw [mainTerm]
  linarith [mul_nonpos_of_nonpos_of_nonneg hg hv]

lemma scale_cases (p : Params) (ha : 0 ≤ p.α) : scale p ^ 2 = -p.k ∨ scale p = p.α/2 := by
  unfold scale
  rcases le_total (Real.sqrt (-p.k)) (p.α/2) with h|h
  · exact Or.inr (max_eq_right h)
  by_cases hk : 0 ≤ -p.k
  · exact Or.inl (by rw [max_eq_left h,Real.sq_sqrt hk])
  exact Or.inr (max_eq_right (by rw [Real.sqrt_eq_zero_of_nonpos (not_le.mp hk).le]; positivity))

end CrossZero.Distance
