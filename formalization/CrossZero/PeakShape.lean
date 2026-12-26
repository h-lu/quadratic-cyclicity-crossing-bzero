module

public import CrossZero.PeakForm

@[expose] public section

/-! Pointwise conversion to the shape used for counting. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Peak
open Horizontal Saddle
variable {a c v : ℝ} {K : Set BasePoint} {J N : ℕ}
  {b : Chart K (8+1)} {w : Weight b (N+1)} {x : Family}
variable {p : Settings} {z : Zoom}

open Center
variable {G A k T : ℝ}

variable {ι : Type*} {F : Filter ι} {X : ι → Data}
variable {f : Shot w c v a J} {g : Shot w c v (-a) J}

variable {Z : ι → Zoom}

variable {ρ : ι → ℝ} {j r : ℝ}

variable {i₀ : Shot w c v p.a J} {i₁ : Shot w c v (-p.a) J}


lemma num_factor {t s : ℝ} {A C V : ℝ → ℝ} (ht : 0 < t) (hv : 0 < V t)
    (hV : DifferentiableAt ℝ V t)
    (he : ∀ᶠ r in 𝓝 t, numerator f g (atTime z r) = V r*threeN f g (atTime z r) s (A r) (C r)) :
    ∃ U : ℝ → ℝ, 0 < U t ∧ DifferentiableAt ℝ U t ∧
      ∀ᶠ r in 𝓝 t, numerator f g (atTime z r) = U r*Hform f g z s A C r := by
  refine ⟨fun r => V r*Three.power J (exponent f z) r,mul_pos hv (Three.power_pos _ _ ht),
    hV.mul (Three.power_deriv _ _ ht).differentiableAt,?_⟩
  filter_upwards [he,lt_mem_nhds ht] with r hr hp
  rw [hr,Hform_eq f g z s A C hp,pow_time f z hp,mul_assoc,
    mul_div_cancel₀ _ (Three.power_pos _ _ hp).ne']

lemma form_neg {t s : ℝ} {A C : ℝ → ℝ} (ht : 0 < t) (hs : 0 < s)
    (ha : 0 < 1+s*A t) (hc : 0 < C t) (hz : 0 < z.1) (hl : f.endpoint z ≤ 0)
    (hr : 0 ≤ g.endpoint (revZ z)) (hn : f.endpoint z ≠ 0 ∨ g.endpoint (revZ z) ≠ 0) :
    Hform f g z s A C t < 0 := by
  have hd : 0 < scaleD c z := pow_pos (mul_pos f.exit.scale hz) _
  exact div_neg_of_neg_of_pos (Three.negative (Three.power_pos _ _ ht) (Three.power_pos _ _ ht)
    ha hc (mul_pos hd hs) hl hr hn) (Three.power_pos _ _ ht)

lemma form_pos {t s : ℝ} {A C : ℝ → ℝ} (ht : 0 < t) (hs : 0 < s)
    (ha : 0 < 1+s*A t-scaleD c z*s*g.shift (revZ (atTime z t))*C t)
    (hc : 0 < C t) (hz : 0 < z.1) (hl : 0 ≤ f.endpoint z)
    (hr : g.endpoint (revZ z) ≤ 0) (hn : f.endpoint z ≠ 0 ∨ g.endpoint (revZ z) ≠ 0)
    (hp : 0 < g.reduced (revZ (atTime z t))) :
    0 < Hform f g z s A C t := by
  have hd : 0 < scaleD c z := pow_pos (mul_pos f.exit.scale hz) _
  rw [Shot.decompose,show revZ (atTime z t) = atTime (revZ z) t from rfl,
    pow_time g (revZ z) ht,atTime_endpoint] at hp
  exact div_pos (Three.positive (Three.power_pos _ _ ht) (Three.power_pos _ _ ht)
    hc (mul_pos hd hs) hl hr hn ha hp) (Three.power_pos _ _ ht)

theorem shape {t s : ℝ} {A C V : ℝ → ℝ} (ht : 0 < t) (hs : 0 < s)
    (ha : 0 < 1+s*A t) (hc : 0 < C t) (hv : 0 < V t)
    (hd : 0 < 1+s*A t-scaleD c z*s*g.shift (revZ (atTime z t))*C t)
    (hA : HasDerivAt A (deriv A t) t) (hC : HasDerivAt C (deriv C t) t)
    (hV : DifferentiableAt ℝ V t)
    (he : ∀ᶠ r in 𝓝 t, numerator f g (atTime z r) = V r*threeN f g (atTime z r) s (A r) (C r))
    (hl : 0 < Three.lower J (exponent f z) C t)
    (hp : 0 < Htest f g z s A C t) (hi : 0 < deriv (Htest f g z s A C) t) :
    ShapeAt f g z (Hform f g z s A C) (Htest f g z s A C) t := by
  have hj : 0 < (J:ℝ) := by exact_mod_cast f.power
  exact ⟨hp,hi,Three.derivative hj hs ht hA hC hl _ _ _ _,form_neg ht hs ha hc,
    form_pos ht hs hd hc,num_factor ht hv hV he⟩

end CrossZero.UpperArc.Peak
