module

public import CrossZero.AnchorSmooth

@[expose] public section

/-! Differentiate along β with t fixed. The implicit drift selects
exactly the tangent tested by the bottom action estimate. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Cusp.Anchor
open Horizontal UpperArc UpperArc.Peak
open Transition (uL uR L_pos R_pos μ)
variable {β γ h s t l u δ ε M : ℝ} {p : Settings} {z : Zoom}
  {ι : Type*} {F : Filter ι} {Z : ι → Zoom} {T H B D : ι → ℝ}
variable {B₀ : ℝ} {N J : ℕ} {b : Chart (outer B₀) (8+1)} {w : Weight b (N+1)}
  {c v a : ℝ} {f : Shot w c v 1 J} {g : Shot w c v (-1) J}
open Mixed
variable {σ : Space → ℝ} {x : Plane} {n : ℕ}

lemma on_line {L : Foot → ℝ} {y : ℝ → Foot} {r θ : ℝ}
    (hc : DifferentiableAt ℝ L (y β))
    (hy : HasDerivAt y (r • ((direction θ,0) : Foot)) β) :
    HasDerivAt (L ∘ y) (r*paramD L θ (y β)) β := by
  have hh := hc.hasFDerivAt.comp_hasDerivAt _ hy
  rw [map_smul] at hh
  exact hh

lemma line_neg {L R : Foot → ℝ} {y : ℝ → Foot} {r θ : ℝ}
    (hr : 0 < r) (hy : HasDerivAt y (r • ((direction θ,0) : Foot)) β)
    (ha : Falling L R (y β)) (hc : DifferentiableAt ℝ R (y β))
    (he : ∀ᶠ u in 𝓝 β, L (y u) = 0) :
    ∃ d < (0:ℝ), HasDerivAt (R ∘ y) d β := by
  have hl := on_line ha.2.2.1 hy
  have hz : HasDerivAt (L ∘ y) 0 β := (hasDerivAt_const β (0:ℝ)).congr_of_eventuallyEq he
  have hθ := (mul_eq_zero.mp (hl.unique hz)).resolve_left hr.ne'
  rw [partial_add] at hθ
  have hb : θ = bend L (y β) := (eq_div_iff ha.1.ne').mpr (eq_neg_of_add_eq_zero_right hθ)
  obtain ⟨d,hd,hv⟩ := ha.2.2.2
  have hi := (partial_law hc _).unique hv
  rw [← hb] at hi
  exact ⟨_,mul_neg_of_pos_of_neg hr (hi.trans_lt hd),on_line hc hy⟩

namespace OnGraph
variable (r : OnGraph f g σ h (t,β))
include r

lemma line : ∃ θ, HasDerivAt (fun y => X c σ h (t,y)) ((h/c) • ((direction θ,0) : Foot)) β := by
  have hs := (r.drift.comp _ (input_c c h).contDiffAt).differentiableAt one_ne_zero
  have hd := (hs.comp β (f := fun y => (t,y)) (by fun_prop)).hasDerivAt
  let d := deriv (fun y => σ (input c h (t,y))) β
  have he : HasDerivAt (fun y => X c σ h (t,y))
      ((((0,0),(0,h/c),(0,d)),0) : Foot) β :=
    ((hasDerivAt_const β ((h/c,1) : Plane)).prodMk
      (((hasDerivAt_const β (-1:ℝ)).prodMk
        (((hasDerivAt_id' β).const_mul (h/c)).congr_deriv (mul_one _))).prodMk
        ((hasDerivAt_const β (0:ℝ)).prodMk hd))).prodMk (hasDerivAt_const β t)
  refine ⟨d/(h/c),he.congr_deriv ?_⟩
  simp [direction,mul_div_cancel₀ _ (div_pos r.scale f.exit.scale).ne']

lemma decreasing : deriv (fun y => eqD f σ h (t,y)) β < 0 := by
  have hc : Tendsto (fun y => (t,y)) (𝓝 β) (𝓝 (t,β)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  obtain ⟨θ,hθ⟩ := r.line
  obtain ⟨d,hd,he⟩ := line_neg (div_pos r.scale f.exit.scale) hθ r.fall r.action
    (hc.eventually r.equation)
  have hu : HasDerivAt (fun y => h^2*eqD f σ h (t,y)) d β :=
    he.congr_of_eventuallyEq (hc.eventually r.agrees)
  have hv := hu.deriv
  rw [deriv_const_mul_field] at hv
  exact neg_of_mul_neg_right (hv.trans_lt hd) (sq_nonneg _)

end OnGraph
end CrossZero.Cusp.Anchor
