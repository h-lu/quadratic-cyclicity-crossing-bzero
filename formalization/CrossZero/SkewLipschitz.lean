module

public import CrossZero.SkewBounds

@[expose] public section

/-! A bounded invariant section is Lipschitz under first-order
domination. -/
noncomputable section
open Set Filter Topology Metric
namespace CrossZero.Fiber
variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F]
  {n : ℕ} {ρ R : ℝ} {f : E → E} {Q : E × F × F → F} {u : E → F}

omit [NormedSpace ℝ F] in
lemma pair_le {x y : F} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) : ‖(x,y)‖ ≤ R := by
  rw [Prod.norm_def]
  exact max_le hx hy

namespace Skew
variable (s : Skew f Q (n+1) ρ R)
include s

lemma base_step {C : ℝ} (hC : ∀ x y, ‖y‖ ≤ R → ‖fderiv ℝ Q (x,y)‖ ≤ C)
    (x y : E) (v : F × F) (hv : ‖v‖ ≤ R) : ‖Q (x,v) - Q (y,v)‖ ≤ C * ‖x-y‖ := by
  have he : ‖(x,v)-(y,v)‖ = ‖x-y‖ := by simp [Prod.norm_def]
  rw [← he]
  refine (convex_univ (𝕜 := ℝ) (E := E) |>.prod (convex_closedBall (0:F × F) R)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => s.smooth.differentiable (by simp) z)
    ?_
    ⟨mem_univ _,mem_closedBall_zero_iff.mpr hv⟩ ⟨mem_univ _,mem_closedBall_zero_iff.mpr hv⟩
  intro z hz
  exact hC z.1 z.2 (mem_closedBall_zero_iff.mp hz.2)

theorem sol_lip [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (he : Solves f Q u) (hb : ∀ x, ‖u x‖ ≤ R) :
    ∃ L ≥ (0:ℝ), Lip L u := by
  obtain ⟨C,hC,hg⟩ := s.bound
  have hpos := s.nonneg
  have hg' := sub_pos.mpr s.small
  have hR := (norm_nonneg _).trans (hb 0)
  let L := C / (1-2*ρ)
  have hL : 0 ≤ L := div_nonneg hC hg'.le
  have heq : (1-2*ρ)*L=C := mul_div_cancel₀ _ hg'.ne'
  have h (k : ℕ) (x y : E) :
      ‖u x-u y‖ ≤ L*‖x-y‖ + (2*R)*ρ^k := by
    induction k generalizing x y with
    | zero =>
      rw [pow_zero,mul_one]
      exact (norm_sub_le _ _).trans ((add_le_add (hb x) (hb y)).trans (by
        linarith [mul_nonneg hL (norm_nonneg (x-y))]))
    | succ k ih =>
      have h1 := s.base_step hg x y _ (pair_le (hb y) (hb (f y)))
      have h2 := lip_param (x := x) (s.smooth.differentiable (by simp)) hpos (s.shrink x)
        (pair_le (hb x) (hb (f x))) (pair_le (hb y) (hb (f y)))
      have hu : ‖(u x,u (f x))-(u y,u (f y))‖ ≤ L*(2*‖x-y‖) + (2*R)*ρ^k := by
        rw [Prod.norm_def,max_le_iff]
        exact ⟨(ih x y).trans (by gcongr; linarith [norm_nonneg (x-y)]),
          (ih (f x) (f y)).trans (add_le_add_left
            (mul_le_mul_of_nonneg_left (s.base_lip x y) hL) _)⟩
      rw [he x,he y]
      refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add
        (h2.trans (mul_le_mul_of_nonneg_left hu hpos)) h1).trans ?_)
      rw [pow_succ]
      exact le_of_eq (by linear_combination -‖x-y‖*heq)
  refine ⟨L,hL,fun x y => ?_⟩
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hpos (by linarith [s.small])).const_mul (2*R)
  simpa using ge_of_tendsto (ht.const_add (L*‖x-y‖)) (Eventually.of_forall fun k => h k x y)

end Skew
end CrossZero.Fiber
