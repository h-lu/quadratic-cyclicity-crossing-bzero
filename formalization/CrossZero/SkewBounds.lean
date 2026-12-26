module

public import CrossZero.DerivativeDefect

@[expose] public section

/-! Bounds on a section equation that reads a section here and at
one transported point. Product spaces use the max norm. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Fiber

variable {E F G H : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedAddCommGroup G] [NormedAddCommGroup H]
  [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G] [NormedSpace ℝ H]

lemma clm_pair {n : ℕ∞ω} {A : H → E →L[ℝ] F} {B : H → E →L[ℝ] G}
    (ha : ContDiff ℝ n A) (hb : ContDiff ℝ n B) :
    ContDiff ℝ n (fun x => (A x).prod (B x)) :=
  (ContinuousLinearMap.prodL ℝ (𝕜 := ℝ) (E := E) (F := F) (G := G)).contDiff.comp (ha.prodMk hb)

lemma lip_der {f : E → F} {c : ℝ} (hd : Differentiable ℝ f) (h : ∀ x, ‖fderiv ℝ f x‖ ≤ c) :
    Lip c f := by
  intro x y
  exact (convex_univ (𝕜 := ℝ) (E := E)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hd z) (fun z _ => h z) (mem_univ y) (mem_univ x)

lemma lip_param {g : E × F → G} {x : E} {R c : ℝ}
    (hd : Differentiable ℝ g) (hc : 0 ≤ c)
    (h : ∀ y, ‖y‖ ≤ R → ∀ w, ‖fderiv ℝ g (x,y) (0,w)‖ ≤ c * ‖w‖)
    {y z : F} (hy : ‖y‖ ≤ R) (hz : ‖z‖ ≤ R) :
    ‖g (x,y)-g (x,z)‖ ≤ c * ‖y-z‖ := by
  have hf (w : F) : HasFDerivAt (fun y => g (x,y))
      ((fderiv ℝ g (x,w)).comp (ContinuousLinearMap.inr ℝ E F)) w :=
    (hd (x,w)).hasFDerivAt.comp (f := fun y => (x,y)) w
      ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))
  apply (convex_closedBall (0:F) R).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun y => g (x,y)) (𝕜 := ℝ) (fun t _ => (hf t).hasFDerivWithinAt) ?_
      (mem_closedBall_zero_iff.mpr hz) (mem_closedBall_zero_iff.mpr hy)
  exact fun t ht => ContinuousLinearMap.opNorm_le_bound _ hc
    (h t (mem_closedBall_zero_iff.mp ht))

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
lemma Lip.graph {f : E → F} {L : ℝ} (h : Lip L f) : Lip (max 1 L) (fun y => (y,f y)) := by
  intro x y
  rw [Prod.norm_def,max_mul_of_nonneg _ _ (norm_nonneg _),one_mul]
  exact max_le_max le_rfl (h _ _)

lemma Approx.graph {f : E → F} {x : E} {D : E →L[ℝ] F} {c : ℝ}
    (h : Approx f D x c) (hc : 0 ≤ c) :
    Approx (fun y => (y,f y)) ((ContinuousLinearMap.id ℝ E).prod D) x c :=
  ((approx_exact (hasFDerivAt_id (𝕜 := ℝ) x)).weaken hc).pair h

lemma Approx.apply_graph {f : E → F} {x : E} {D : E →L[ℝ] F} {c L r : ℝ}
    (h : Approx f D x c) (hc : 0 ≤ c) (hl : Lip L f)
    {Q : E × F → G} {A : E × F →L[ℝ] G} (hd : HasFDerivAt Q A (x,f x))
    (hr : 0 ≤ r) (ha : ∀ w, ‖A (0,w)‖ ≤ r * ‖w‖) :
    Approx (fun y => Q (y,f y)) (A.comp ((ContinuousLinearMap.id ℝ E).prod D)) x (r*c) := by
  have hb (y : E) : ‖A ((y,f y)-(x,f x)-((ContinuousLinearMap.id ℝ E).prod D) (y-x))‖ ≤
      r*‖(y,f y)-(x,f x)-((ContinuousLinearMap.id ℝ E).prod D) (y-x)‖ := by
    have he : (y,f y)-(x,f x)-((ContinuousLinearMap.id ℝ E).prod D) (y-x) =
        (0,f y-f x-D (y-x)) := Prod.ext (sub_self _) rfl
    rw [he,Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]
    exact ha _
  have hh := (approx_exact hd).comp_bound (f := fun z => (z,f z)) (x := x) (h.graph hc) hl.graph
    (le_max_of_le_left zero_le_one) le_rfl hr hb
  simpa only [zero_mul,zero_add] using hh

structure Skew (f : E → E) (Q : E × F × F → F) (n : ℕ) (ρ R : ℝ) : Prop where
  base : ContDiff ℝ n f
  smooth : ContDiff ℝ n Q
  bounded : ∀ x, ‖fderiv ℝ f x‖ ≤ 2
  shrink : ∀ x y, ‖y‖ ≤ R → ∀ w, ‖fderiv ℝ Q (x,y) (0,w)‖ ≤ ρ * ‖w‖
  nonneg : 0 ≤ ρ
  gap : ρ * 2^n < 1
  outside : ∃ M : ℝ, ∃ A : E →L[ℝ] E, ∃ B : E × F × F →L[ℝ] F, ∀ x, M < ‖x‖ →
    fderiv ℝ f x = A ∧ ∀ y, fderiv ℝ Q (x,y) = B

def Solves (f : E → E) (Q : E × F × F → F) (u : E → F) := ∀ x, u x = Q (x,u x,u (f x))

namespace Skew
variable {n : ℕ} {ρ R : ℝ} {f : E → E} {Q : E × F × F → F} (s : Skew f Q (n+1) ρ R)

include s in
lemma lower : Skew f Q n ρ R := by
  have h : (n : ℕ∞ω) ≤ ↑(n+1 : ℕ) := by exact_mod_cast Nat.le_succ n
  refine ⟨s.base.of_le h,s.smooth.of_le h,s.bounded,s.shrink,s.nonneg,?_,s.outside⟩
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.le_succ n)) s.nonneg) s.gap

include s in
lemma base_lip : Lip 2 f := lip_der (s.base.differentiable (by simp)) s.bounded

include s in
lemma small : 2*ρ < 1 := by
  rw [mul_comm]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (le_self_pow₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : n+1 ≠ 0)) s.nonneg) s.gap

include s in
lemma bound [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] :
    ∃ C ≥ (0:ℝ), ∀ x y, ‖y‖ ≤ R → ‖fderiv ℝ Q (x,y)‖ ≤ C := by
  obtain ⟨M,A,B,h⟩ := s.outside
  obtain ⟨C,hC⟩ := ((isCompact_closedBall (0:E) M).prod
    (isCompact_closedBall (0:F × F) R)).exists_bound_of_continuousOn
    (s.smooth.continuous_fderiv (by simp)).continuousOn
  refine ⟨max C ‖B‖,le_max_of_le_right (norm_nonneg _),fun x y hy => ?_⟩
  rcases le_or_gt ‖x‖ M with hx|hx
  · exact (hC _ ⟨mem_closedBall_zero_iff.mpr hx,mem_closedBall_zero_iff.mpr hy⟩).trans
      (le_max_left _ _)
  rw [(h x hx).2]
  exact le_max_right _ _

end Skew
end CrossZero.Fiber
