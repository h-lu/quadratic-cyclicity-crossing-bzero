module

public import CrossZero.CuspLinearRate

@[expose] public section

/-! Two powers of the foot coordinate cancel exactly. The remaining
pole in the moving distance has order two before integration. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Cusp
open Horizontal UpperArc UpperArc.Corner
variable {K : Set BasePoint} {N : ℕ} {b : Chart K (8+1)} {W : Weight b (N+1)}
  {p : Settings} {c a k v r θ t y l : ℝ} {z : Zoom} {x : Foot}
  {ι : Type*} {F : Filter ι} {Z : ι → Zoom} {T : ι → ℝ}
  {h : Pair W c v}

def curvature (h : Pair W c v) := Fiber.divide (linearRate h)
def errorRate (h : Pair W c v) (θ : ℝ) (x : Foot) :=
  -(paramD (curvature h) θ x)/(h.e.j h.r.g x)^2

lemma curvature_c (h : Pair W c v) : ContDiffAt ℝ 1 (curvature h) tip :=
  Fiber.divide_smooth_zero (n := 0) ((linearRate_c h).of_le (by norm_num))

lemma errorRate_c (h : Pair W c v) :
    ContinuousAt (fun u : ℝ × Foot => errorRate h u.1 u.2) (0,tip) := by
  have hs : ContinuousAt (fun u : ℝ × Foot => h.e.j h.r.g u.2) (0,tip) :=
    (h.e.j_c h.r.g).continuousAt.comp (x := ((0:ℝ),tip)) (f := Prod.snd) continuousAt_snd
  have he : (h.e.j h.r.g tip)^2 ≠ 0 := by simp
  exact (partial_c (curvature_c h)).neg.div (hs.pow 2) he

lemma time_split (h : Pair W c v) (x : Foot) :
    h.m x = x.2*linearRate h (x.1,0)+x.2^2*curvature h x := by
  have he := Fiber.divide_mul (linearRate h) x
  rw [curvature,sq,mul_assoc x.2 x.2,he]
  change x.2*(x.2-h.e.τ x.1)*h.e.j h.r.g x = _
  unfold linearRate
  ring

lemma time_jet (h : Pair W c v) :
    ∀ᶠ x in 𝓝 tip, ∀ θ, paramD h.m θ x = x.2^2*paramD (curvature h) θ x := by
  filter_upwards [continuousAt_fst.eventually (fixed_linearRate h),
    (curvature_c h).eventually (by simp),h.m_c.eventually (by simp)] with x hx hc hm θ
  apply (partial_law (hm.differentiableAt (by norm_num)) θ).unique
  have he := ((partial_law (hc.differentiableAt one_ne_zero) θ).const_mul (x.2^2)).const_add
    (x.2*linearRate h (x.1,0))
  refine he.congr_of_eventuallyEq ?_
  filter_upwards [hx θ] with t ht
  rw [Function.comp_apply,time_split]
  simp only [slide,ht,Function.comp_apply]

lemma pole_law (h : Pair W c v) :
    ∀ᶠ x in 𝓝 tip, h.e.edge x.1 < x.2 → ∀ θ,
      HasDerivAt (fun t => paramD (attenuation h) θ (x.1,t))
        (errorRate h θ x/(x.2-h.e.τ x.1)^2) x.2 := by
  filter_upwards [time_jet h,attenuation_jet h] with x hm he hw θ
  have hp := (le_max_left ..).trans_lt hw
  refine (he hw θ).congr_deriv ?_
  rw [hm,Pair.m,End.M,errorRate,mul_pow,mul_pow]
  rw [mul_assoc (x.2^2),← mul_neg,mul_div_mul_left _ _ (sq_pos_of_pos hp).ne',
    ← div_mul_eq_div_div,mul_comm ((h.e.j h.r.g x)^2)]

end CrossZero.Cusp
