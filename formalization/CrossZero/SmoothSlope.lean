module

public import CrossZero.Hadamard
public import CrossZero.ParamGraph

@[expose] public section

/-! A single divided difference on a neighbourhood of a compact set,
with derivative values on the zero section. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Fiber

def divide {P : Type} (f : P × ℝ → ℝ) (x : P × ℝ) :=
  if x.2 = 0 then Saddle.lastD f x else (f x-f (x.1,0))/x.2

lemma divide_mul {P : Type} (f : P × ℝ → ℝ) (x : P × ℝ) :
    x.2 * divide f x = f x-f (x.1,0) := by
  rcases x with ⟨p,t⟩
  by_cases h : t = 0
  · simp [h]
  · simp [divide,h,mul_div_cancel₀]

lemma divide_zero {P : Type} {f : P × ℝ → ℝ} {p : P} {t : ℝ}
    (h0 : ∀ᶠ s in 𝓝 (0:ℝ), f (p,s) = 0) (ht : f (p,t) = 0) :
    divide f (p,t) = 0 := by
  by_cases h : t = 0
  · subst t
    exact (ite_eq_left rfl).trans ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq
      (f₁ := fun s => f (p,s)) h0).deriv
  · simp [divide,h,ht,h0.self_of_nhds]

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {f : P × ℝ → ℝ} {p : P} {t : ℝ} {n : ℕ}

lemma divide_smooth_zero (h : ContDiffAt ℝ (n+2:ℕ) f (p,0)) :
    ContDiffAt ℝ (n+1:ℕ) (divide f) (p,0) := by
  obtain ⟨A,hA,he⟩ := Saddle.smooth_division (n := n+1) h
  refine hA.congr_of_eventuallyEq ?_
  filter_upwards [hA.eventually (by simp),eventually_eventually_nhds.mpr he] with x hx hg
  rcases x with ⟨y,u⟩
  by_cases hu : u = 0
  · subst u
    have hd : HasDerivAt (fun t => f (y,t)) (A (y,0)) 0 := by
      have hh := ((hasDerivAt_id' (0:ℝ)).mul (Saddle.lastD_eq (n := n) hx)).const_add (f (y,0))
      apply (hh.congr_deriv (by simp)).congr_of_eventuallyEq
      exact (show ContinuousAt (fun t => (y,t)) (0:ℝ) by fun_prop).eventually hg
    exact (ite_eq_left rfl).trans hd.deriv
  · apply mul_left_cancel₀ hu
    rw [show u * divide f (y,u) = _ from divide_mul f (y,u),hg.self_of_nhds]
    dsimp
    ring

lemma divide_smooth (h : ContDiffAt ℝ (n+2:ℕ) f (p,t))
    (h₀ : ContDiffAt ℝ (n+2:ℕ) f (p,0)) :
    ContDiffAt ℝ (n+1:ℕ) (divide f) (p,t) := by
  by_cases ht : t = 0
  · subst t
    exact divide_smooth_zero h₀
  have hc : ContDiffAt ℝ (n+2:ℕ) (fun q : P × ℝ => f (q.1,0)) (p,t) :=
    h₀.comp (f := fun q : P × ℝ => (q.1,0)) _ (contDiffAt_fst.prodMk contDiffAt_const)
  have hd := (h.sub hc).div contDiffAt_snd ht
  refine (hd.of_le (by exact_mod_cast Nat.le_succ (n+1))).congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_snd.eventually (eventually_ne_nhds ht)] with q hq
  exact ite_eq_right hq

end CrossZero.Fiber
