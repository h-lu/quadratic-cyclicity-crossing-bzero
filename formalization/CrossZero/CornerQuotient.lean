module

public import CrossZero.CornerCompareSlope

@[expose] public section

/-! The derivative of the quotient test has the sign of the
endpoint times the second comparison function. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Corner
open Horizontal Fiber Saddle
variable {c s t u v a w κ y : ℝ} {p : Settings} {x : Family} {z : Zoom}

variable {K : Set BasePoint} {N : ℕ} {b : Chart K (8+1)}
  {W : Weight b (N+1)} {M : ℝ}
open Peak (atTime)

open Center
open Peak (onAxis zoom_onAxis adjustTime)
open Pole (lin quad rest split_axes axisSlice)
namespace Pair
variable (h : Pair W c v) {G₀ A₀ : ℝ} {y : Data}
variable {q : Signal} {R : Signal → ℝ} {n : ℕ}

lemma quotient_law {Z J η : ℝ → ℝ} {m z j : ℝ}
    (hm : 0 < m) (he : 0 < η t) (hj : 0 < J t)
    (hd : HasDerivAt η (η t/m) t) (hz : HasDerivAt Z z t) (hu : HasDerivAt J j t)
    (G ρ : ℝ) :
    HasDerivAt (fun t => G-ρ*(Z t/(η t*J t)))
      ((m*η t*J t)⁻¹*ρ*(Z t-m*(z-Z t*(j/J t)))) t := by
  have hh := ((hz.div (hd.mul hu) (mul_pos he hj).ne').const_mul ρ).const_sub G
  refine hh.congr_deriv ?_
  simp only [Pi.mul_apply]
  field_simp
  ring

def unit (q : Signal) := h.η (viewZ c q)*h.J q

lemma F₁_d (G A : ℝ) : ∀ᶠ q in 𝓝 (ref G A), h.allowed (viewZ c q) →
    0 < h.unit q ∧ DifferentiableAt ℝ (along h.unit q) (time q) ∧
      ∃ k > 0, HasDerivAt (along h.F₁ q) (k*h.R₀ q.2*h.T q) (time q) := by
  have ht := view_t c G A
  filter_upwards [h.rises G A,ht.eventually h.atten,ht.eventually h.m_pos,
    (h.Z_c G A).eventually (by simp),(h.J_c G A).eventually (by simp)]
    with q hh he hm hz hj hv
  have hp := hm hv.2.2
  obtain ⟨ha,hd⟩ := he hv.2.2
  have hx : HasDerivAt (fun t => h.η (viewZ c (run q t)))
      (h.η (viewZ c q)/h.m (zoom (viewZ c q))) (time q) := hd
  have hu := along_d (n := 4) hj
  refine ⟨mul_pos ha hh.1,(hx.mul hu).differentiableAt,
    _,inv_pos.mpr (mul_pos (mul_pos hp ha) hh.1),?_⟩
  exact quotient_law (η := fun t => h.η (viewZ c (run q t))) (J := along h.J q)
    (Z := along h.Z q) (t := time q) hp ha hh.1 hx (along_d (n := 4) hz) hu
    q.2.1.1.2 (h.R₀ q.2)

lemma F₁_eq (G A : ℝ) : ∀ᶠ q in 𝓝 (ref G A), h.Solves q.2 q.1 → h.allowed (viewZ c q) →
    h.num (viewZ c q) = h.unit q*h.F₁ q := by
  filter_upwards [h.F₁_d G A,h.canonical G A] with q hh hc hs hv
  have hp := (hh hv).1
  rw [hc hs hv,F₁,mul_sub,mul_left_comm (h.unit q) (h.R₀ q.2),
    show h.η (viewZ c q)*h.J q = h.unit q from rfl,mul_div_cancel₀ _ hp.ne',unit]
  ring

end Pair
end CrossZero.UpperArc.Corner
