module

public import CrossZero.PeakDenominator

@[expose] public section

/-! Return to the original height. In this coordinate the test
is strictly decreasing. The factor at a stationary comparison
is retained through the second derivative. -/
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


structure Pattern (D H T : ℝ → ℝ) (L R Q : ℝ) : Prop where
  pos : 0 < T Q
  fall : deriv T Q < 0
  slope : ∃ k > 0, HasDerivAt H (k*L*(R-T Q)) Q
  unit : ∃ e > 0, deriv D Q = e*H Q ∧ (H Q = 0 → deriv (deriv D) Q = e*deriv H Q)
  neg : L ≤ 0 → 0 ≤ R → (L ≠ 0 ∨ R ≠ 0) → H Q < 0
  plus : 0 ≤ L → R ≤ 0 → (L ≠ 0 ∨ R ≠ 0) → 0 < H Q

def paramQ (f : Shot w c v a J) (z : Zoom) := f.param (zoom z).1

lemma ShapeAt.pattern {H T : ℝ → ℝ} {t : ℝ} (h : ShapeAt f g z H T t)
    (hb : Both f g (zoom (atTime z t))) (hz : 0 < z.1) (hs : SmoothAt f g (atTime z t)) :
    Pattern ((field c z).D 1) (H ∘ paramQ f z) (T ∘ paramQ f z)
      (f.endpoint z) (scaleD c z*g.endpoint (revZ z)) (atQ f z t) := by
  have ht : 0 < t := hb.left.good.time
  have hd : 0 < scaleD c z := pow_pos (mul_pos f.exit.scale hz) _
  let x := zoom (atTime z t)
  let Q := atQ f z t
  have hm : 0 < x.1.m := hb.left.good.valid.ready.ratio
  have hj : 0 < (J:ℝ) := by exact_mod_cast f.power
  let u := -t/(J:ℝ)*Shot.factor (c := c) (J := J) x
  have hu : u < 0 := mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (neg_neg_of_pos ht) hj)
    hb.left.factor_pos
  have he : paramQ f z Q = t := f.param_top (x := x) hm ht
  have hp : HasDerivAt (paramQ f z) u Q := f.param_deriv (x := x) hm ht
  have hT := (differentiableAt_of_deriv_ne_zero h.rise.ne').hasDerivAt.comp_of_eq Q hp he.symm
  obtain ⟨k,hk,hk'⟩ := h.slope
  have hH := hk'.comp_of_eq Q hp he.symm
  change Pattern _ _ _ _ _ Q
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [Function.comp_apply,he];exact h.pos
  · rw [hT.deriv];exact mul_neg_of_pos_of_neg h.rise hu
  · refine ⟨k*(-u),mul_pos hk (neg_pos.mpr hu),hH.congr_deriv ?_⟩
    rw [Function.comp_apply,he];ring
  · obtain ⟨V,hv,hV,hv'⟩ := h.derivative_factor hb hz hs
    refine ⟨V t,hv,?_,?_⟩
    · rw [Function.comp_apply,he];exact hv'.self_of_nhds
    intro h₀
    rw [Function.comp_apply,he] at h₀
    have h₁ := (hV.hasDerivAt.mul hk')
    have h₂ : HasDerivAt (fun r => deriv ((field c z).D 1) (atQ f z r))
        (deriv V t*H t + V t*(k*f.endpoint z*(T t-scaleD c z*g.endpoint (revZ z)))) t :=
      h₁.congr_of_eventuallyEq hv'
    have h₃ := f.back (F := deriv ((field c z).D 1)) (x := x) hm ht h₂
    rw [hH.deriv]
    refine h₃.deriv.trans ?_
    change (_ * H t + _) * u = _
    rw [h₀];ring
  · intro hl hr hn
    rw [Function.comp_apply,he]
    exact h.neg hz hl (nonneg_of_mul_nonneg_right hr hd)
      (hn.imp_right (fun h => right_ne_zero_of_mul h))
  intro hl hr hn
  rw [Function.comp_apply,he]
  exact h.plus hz hl (nonpos_of_mul_nonpos_right hr hd)
    (hn.imp_right (fun h => right_ne_zero_of_mul h))
    (g.reduced_pos (z := revZ (atTime z t)) hz (by rw [revZ_zoom];exact hb.right))

end CrossZero.UpperArc.Peak
