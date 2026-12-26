module

public import CrossZero.DistanceProbe

@[expose] public section

/-! Exact transverse derivative on the comparison lines
h x = A + m h² q.  The small terms do not depend on q. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Distance

variable {h m A M c θ : ℝ} {z : Plane} {p : Params}

def mainTerm (p : Params) (h m A V : ℝ) :=
  (p.α/h-m)*A - 1 + ((p.α/h-m)*m - p.k/h^2 + p.B*m^2)*V

def offset (p : Params) (h m A : ℝ) := p.b*m*h + 2*p.B*A*m

def rest (p : Params) (h m A M : ℝ) := h*(1-m*h*p.δ+M*A^2) + p.b*A

lemma slope_formula (hh : 0 < h) (hz : line h m z = A) (M : ℝ) :
    slope p h m z = (h*q z)*(mainTerm p h m A (h^2*q z)+offset p h m A) +
      rest p h m A M + (p.B-M*h^2)/h*A^2 := by
  rw [← hz,slope,Params.field,Y_eval]
  unfold mainTerm offset rest line
  field_simp
  ring

lemma slope_pos (hh : 0 < h) (hz : line h m z = A) (hc : 0 < c)
    (hu : c ≤ h*q z) (hθ : 0 < θ) (hb : -2*h^2 ≤ p.B)
    (hd : -θ < offset p h m A) (hr : -c*θ < rest p h m A (-2))
    (hg : 2*θ ≤ mainTerm p h m A (h^2*q z)) : 0 < slope p h m z := by
  rw [slope_formula hh hz (-2)]
  have h₁ := mul_le_mul_of_nonneg_left
    (by linarith : θ ≤ mainTerm p h m A (h^2*q z)+offset p h m A) (hc.le.trans hu)
  have h₂ := mul_le_mul_of_nonneg_right hu hθ.le
  have h₃ := mul_nonneg (div_nonneg (sub_nonneg.mpr hb) hh.le) (sq_nonneg A)
  linarith

lemma slope_neg (hh : 0 < h) (hz : line h m z = A) (hc : 0 < c)
    (hu : c ≤ h*q z) (hθ : 0 < θ) (hb : p.B ≤ 0)
    (hd : offset p h m A < θ) (hr : rest p h m A 0 < c*θ)
    (hg : mainTerm p h m A (h^2*q z) ≤ -2*θ) : slope p h m z < 0 := by
  rw [slope_formula hh hz 0,zero_mul,sub_zero]
  have h₁ := mul_le_mul_of_nonneg_left
    (by linarith : mainTerm p h m A (h^2*q z)+offset p h m A ≤ -θ) (hc.le.trans hu)
  have h₂ := mul_le_mul_of_nonneg_right hu hθ.le
  have h₃ := mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hb hh.le)
    (sq_nonneg A)
  linarith

lemma offset_limit (m A : ℝ) :
    Tendsto (fun p => offset p (scale p) m A) (𝓝 0) (𝓝 0) := by
  have hc : Continuous (fun p => offset p (scale p) m A) := by
    unfold offset scale Params.b Params.k Params.α Params.B
    fun_prop
  simpa [offset,Params.b,Params.B] using hc.tendsto 0

lemma rest_limit (m A M : ℝ) :
    Tendsto (fun p => rest p (scale p) m A M) (𝓝 0) (𝓝 0) := by
  have hc : Continuous (fun p => rest p (scale p) m A M) := by
    unfold rest scale Params.b Params.k Params.α Params.δ
    fun_prop
  simpa [rest,scale,Params.b,Params.k,Params.α] using hc.tendsto 0

end CrossZero.Distance
