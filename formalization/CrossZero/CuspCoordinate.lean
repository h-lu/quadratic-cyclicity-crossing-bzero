module

public import CrossZero.TheoremTwentyOne

@[expose] public section

/-! The equations of Theorem 21 are intrinsic. Here Q = χ(z) is
any increasing regular height coordinate and d is a fixed positive
normalization. We differentiate the two composed arrival maps. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.Cusp

variable {p : Params} {χ : ℝ → ℝ} {z d : ℝ}

def chartD (p : Params) (d : ℝ) (χ : ℝ → ℝ) (z : ℝ) :=
  d * Real.log (deriv (p.FL ∘ χ) z / deriv (p.FR ∘ χ) z)

lemma chart_value (h : p.openTurn (χ z)) (hχ : 0 < deriv χ z) (d : ℝ) :
    chartD p d χ z = d*p.D 1 (χ z) := by
  have hl := differentiableAt_of_deriv_ne_zero h.slopes.1.ne
  have hr := differentiableAt_of_deriv_ne_zero h.slopes.2.ne
  have ht := differentiableAt_of_deriv_ne_zero hχ.ne'
  rw [chartD,deriv_comp z hl ht,deriv_comp z hr ht,mul_div_mul_right _ _ hχ.ne']
  simp [Params.D]

lemma chart_law (h : p.openTurn (χ z)) (hχ : ∀ᶠ t in 𝓝 z, 0 < deriv χ t) (d : ℝ) :
    HasDerivAt (chartD p d χ) (d*(deriv (p.D 1) (χ z)*deriv χ z)) z := by
  have ht := differentiableAt_of_deriv_ne_zero hχ.self_of_nhds.ne'
  have hd := ((h.D_smooth 1).here.differentiableAt (by simp)).hasDerivAt
  apply ((hd.comp z ht.hasDerivAt).const_mul d).congr_of_eventuallyEq
  filter_upwards [ht.continuousAt.eventually h.eventually,hχ] with t ho ht'
  exact chart_value ho ht' d

theorem triple_coordinate (hd : 0 < d) (hχ : ∀ᶠ t in 𝓝 z, 0 < deriv χ t) :
    Triple p (χ z) ↔ p.openTurn (χ z) ∧ (p.FL ∘ χ) z - (p.FR ∘ χ) z = 0 ∧
      chartD p d χ z = 0 ∧ deriv (chartD p d χ) z = 0 := by
  refine and_congr_right fun h => ?_
  rw [chart_value h hχ.self_of_nhds d,(chart_law h hχ d).deriv]
  simp [hd.ne',hχ.self_of_nhds.ne',Params.f]

end CrossZero.Cusp
