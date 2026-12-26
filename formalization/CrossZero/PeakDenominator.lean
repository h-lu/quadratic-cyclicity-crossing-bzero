module

public import CrossZero.PeakIncreasing

@[expose] public section

/-! The open-turn denominator is differentiable in ramified time.
Cancelling it preserves multiplicity at a stationary zero. -/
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


lemma Shot.reduced_diff {f : Shot w c v a J} {t : ℝ} (ht : 0 < t)
    (h : DifferentiableAt ℝ f.shift (atTime z t)) :
    DifferentiableAt ℝ (fun r => f.reduced (atTime z r)) t := by
  have hh := h.comp t (f := atTime z) (by unfold atTime;fun_prop)
  have he := (differentiableAt_const (x := t) (c := f.endpoint z)).add
    ((Three.power_deriv J (exponent f z) ht).differentiableAt.mul hh)
  refine he.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds ht] with r hr
  rw [Shot.decompose,pow_time f z hr,atTime_endpoint];rfl

def SmoothAt (f : Shot w c v a J) (g : Shot w c v (-a) J) (z : Zoom) :=
  DifferentiableAt ℝ f.shift z ∧ DifferentiableAt ℝ g.shift (revZ z)

lemma smooth_at (hd : p.δ = 0) (hk : p.k = -1)
    (f : Shot w c v p.a J) (g : Shot w c v (-p.a) J) :
    ∀ᶠ z in 𝓝 ((0:ℝ),p,(0:ℝ)), SmoothAt f g z := by
  have h₁ := Shot.shift_c hd hk f
  have h₂ := Shot.shift_c (p := p.flip) (by simp [hd]) hk g
  filter_upwards [h₁.eventually (by simp),(revZ_c (s := 1)).continuous.continuousAt.eventually
    (h₂.eventually (by simp))] with z hz hh
  exact ⟨hz.differentiableAt (by norm_num),hh.differentiableAt (by norm_num)⟩

def atQ (f : Shot w c v a J) (z : Zoom) (t : ℝ) := f.top (zoom (atTime z t))

lemma ShapeAt.derivative_factor {H T : ℝ → ℝ} {t : ℝ} (h : ShapeAt f g z H T t)
    (hb : Both f g (zoom (atTime z t))) (hz : 0 < z.1) (hs : SmoothAt f g (atTime z t)) :
    ∃ V : ℝ → ℝ, 0 < V t ∧ DifferentiableAt ℝ V t ∧
      ∀ᶠ r in 𝓝 t, deriv ((field c z).D 1) (atQ f z r) = V r*H r := by
  have ht : 0 < t := hb.left.good.time
  have hd : 0 < scaleD c z := pow_pos (mul_pos f.exit.scale hz) _
  let y (r : ℝ) := atTime z r
  let D (r : ℝ) := g.reduced (revZ (y r))*f.reduced (y r)
  have hD : 0 < D t := hb.product_pos hz
  have hD' : DifferentiableAt ℝ D t :=
    (Shot.reduced_diff (z := revZ z) ht hs.2).mul (Shot.reduced_diff (z := z) ht hs.1)
  obtain ⟨U,hu,hU,he⟩ := h.factor
  let B (r : ℝ) := Shot.factor (c := c) (J := J) (zoom (y r))
  have hB : 0 < B t := hb.left.factor_pos
  have hB' : DifferentiableAt ℝ B t :=
    by
      change DifferentiableAt ℝ (fun r : ℝ => (c*(zoom z).1.m)^2/r^J) t
      fun_prop (disch := exact (pow_pos ht _).ne')
  have hn := mul_pos hd hD
  have hv : DifferentiableAt ℝ (fun r => U r*B r/(scaleD c z*D r)) t :=
    (hU.mul hB').div (hD'.const_mul _) hn.ne'
  refine ⟨fun r => U r*B r/(scaleD c z*D r),div_pos (mul_pos hu hB) hn,hv,?_⟩
  have hy : ContinuousAt (fun r => zoom (atTime z r)) t :=
    (zoom_c (s := 1)).continuous.continuousAt.comp (f := atTime z) (by unfold atTime;fun_prop)
  filter_upwards [he,hy.eventually hb.near] with r hr hl
  have h₁ := hl.numerator_eq hz
  have h₂ : 0 < D r := hl.product_pos hz
  change deriv ((field c z).D (scaleD c z)) (atQ f z r) * D r =
    numerator f g (atTime z r)*B r at h₁
  rw [Params.D_deriv_factor,hr] at h₁
  rw [div_mul_eq_mul_div,eq_div_iff (mul_pos hd h₂).ne']
  linear_combination h₁

end CrossZero.UpperArc.Peak
