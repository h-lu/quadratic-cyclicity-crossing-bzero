module

public import CrossZero.CuspTangent

@[expose] public section

/-! Transfer parameter curves back to the physical parameters. A
moving height is allowed because rank is tested in all three columns. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Cusp
open Horizontal
variable {K : Set BasePoint} {n N : ℕ} {b : Chart K (n+1)} {W : Weight b (N+1)}
  {p : Settings} {x : BasePoint} {c a k θ l r u v y : ℝ}
open UpperArc
variable {z : Zoom}
variable {ι : Type*} {F : Filter ι} {Z : ι → Zoom} {T : ι → ℝ} {Y R U : Foot → ℝ}

open Mixed
variable {x₀ : Foot} {H G A : Foot → ℝ} {d : ℝ}

def paramCurve (c : ℝ) (H : Foot → ℝ) (x : Foot) (θ t : ℝ) : Space :=
  vars ((shift x.1 θ t).actual c) (H (slide x θ t))

lemma paramCurve_zero (c : ℝ) (H : Foot → ℝ) (x : Foot) (θ : ℝ) :
    paramCurve c H x θ 0 = vars (x.1.actual c) (H x) := by simp [paramCurve]

lemma curve_diff (hc : DifferentiableAt ℝ H x₀) (c θ : ℝ) :
    DifferentiableAt ℝ (paramCurve c H x₀ θ) 0 := by
  have ht := (partial_law hc θ).differentiableAt
  have h₁ : DifferentiableAt ℝ (fun t => c*(x₀.1.b+t)) 0 := by fun_prop
  have h₂ : DifferentiableAt ℝ (fun t => x₀.1.δ+t*θ) 0 := by fun_prop
  change DifferentiableAt ℝ (fun t => (c*(shift x₀.1 θ t).b,(shift x₀.1 θ t).δ,
    H (slide x₀ θ t))) 0
  simp only [shift_b,shift_δ]
  exact h₁.prodMk (h₂.prodMk ht)

lemma curve_eval (c : ℝ) (H : Foot → ℝ) (x : Foot) (θ t : ℝ) :
    arc (base (x.1.actual c)) (paramCurve c H x θ) t =
      jet ((slide x θ t).1.actual c,H (slide x θ t)) := by
  have hb : base ((shift x.1 θ t).actual c) = base (x.1.actual c) := by
    simp [base,Settings.actual,Params.B,Params.k,Params.α,shift,direction,
      Settings.g,Settings.m,Settings.k,Settings.a]
  rw [← hb]
  rfl

structure CompareAt (c d : ℝ) (H G A : Foot → ℝ) (x : Foot) : Prop where
  height : DifferentiableAt ℝ H x
  disp : ∀ᶠ y in 𝓝 x, (y.1.actual c).f (H y) = G y
  log : ∀ᶠ y in 𝓝 x, (y.1.actual c).D d (H y) = A y

namespace CompareAt
variable (h : CompareAt c d H G A x₀)
include h

lemma first (hg : DifferentiableAt ℝ G x₀) (θ : ℝ) :
    deriv (fun t => (arc (base (x₀.1.actual c)) (paramCurve c H x₀ θ) t).1) 0 =
      paramD G θ x₀ := by
  have ht : Tendsto (slide x₀ θ) (𝓝 0) (𝓝 x₀) := by
    simpa only [slide_zero] using (slide_d x₀ θ).continuousAt.tendsto
  refine ((partial_law hg θ).congr_of_eventuallyEq ?_).deriv
  filter_upwards [ht.eventually h.disp] with t hh
  rw [curve_eval]; exact hh

lemma second {e : ℝ} (hd : d ≠ 0) (hs : HasDerivAt (A ∘ slide x₀ θ) e 0) :
    deriv (fun t => (arc (base (x₀.1.actual c)) (paramCurve c H x₀ θ) t).2.1) 0 = e/d := by
  have ht : Tendsto (slide x₀ θ) (𝓝 0) (𝓝 x₀) := by
    simpa only [slide_zero] using (slide_d x₀ θ).continuousAt.tendsto
  refine ((hs.div_const d).congr_of_eventuallyEq ?_).deriv
  filter_upwards [ht.eventually h.log] with t hh
  rw [curve_eval,Function.comp_apply,← hh]
  simp [jet,Params.D,mul_div_cancel_left₀ _ hd]

lemma rank (hd : d ≠ 0) (hg : DifferentiableAt ℝ G x₀)
    (h₁ : 0 < paramD G 1 x₀) (h₂ : 0 < driftD G x₀)
    (h₃ : ∃ e < (0:ℝ), HasDerivAt (A ∘ slide x₀ (bend G x₀)) e 0) :
    Rank (base (x₀.1.actual c)) (vars (x₀.1.actual c) (H x₀)) := by
  obtain ⟨e,he,hh⟩ := h₃
  refine ⟨⟨_,paramCurve_zero c H x₀ 1,curve_diff h.height c 1,
    (h.first hg 1).trans_ne h₁.ne'⟩,_,paramCurve_zero c H x₀ (bend G x₀),
      curve_diff h.height c _,(h.first hg _).trans (bend_zero h₂.ne'),?_⟩
  exact (h.second hd hh).trans_ne (div_ne_zero he.ne hd)

end CompareAt
end CrossZero.Cusp
