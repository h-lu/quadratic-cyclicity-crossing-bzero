module

public import CrossZero.GraphJet

@[expose] public section

/-! The derivative equation for a graph is of the dominated section
type, including its dependence on the transported argument. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Fiber

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F]
  {n : ℕ} {a c : ℝ} {Φ : E × F → E} {G : E × F → F} {u : E → F}

namespace Step
variable (s : Step Φ G c a n)
include s

lemma Qgraph_smooth (hu : ContDiff ℝ n u) : ContDiff ℝ n (Qgraph Φ G c u) := by
  have h1 : ContDiff ℝ n (fderiv ℝ Φ) := s.base.fderiv_right (by simp)
  have h2 : ContDiff ℝ n (fderiv ℝ G) := s.smooth.fderiv_right (by simp)
  have hm : ContDiff ℝ n (fun z : E × Pair E F => (z.1,u z.1)) :=
    contDiff_fst.prodMk (hu.comp contDiff_fst)
  exact ((h2.comp hm).add ((contDiff_const (c := c)).smul
    (contDiff_snd.snd.clm_comp (h1.comp hm)))).clm_comp (clm_pair contDiff_const contDiff_snd.fst)

lemma Qgraph_lip (u : E → F) (x : E) {Y Z : Pair E F} (hY : ‖Y‖ ≤ 3/2) (hZ : ‖Z‖ ≤ 1) :
    ‖Qgraph Φ G c u (x,Y) - Qgraph Φ G c u (x,Z)‖ ≤ 6*a*‖Y-Z‖ :=
  update_lip (s.base_bound (x,u x)) (s.contraction (x,u x)) s.scale s.coeff hY hZ

lemma Qgraph_bound (u : E → F) (x : E) {Y : Pair E F} (hY : ‖Y‖ ≤ 1) :
    ‖Qgraph Φ G c u (x,Y)‖ ≤ 1 :=
  (update_le (s.base_bound (x,u x)) (s.contraction (x,u x)) s.scale s.coeff hY).trans
    (by linarith [s.small,s.nonneg])

lemma Qgraph_outside (u : E → F) (hl : Lip 1 u) :
    ∃ M : ℝ, ∃ A : E →L[ℝ] E, ∃ B : E × Pair E F →L[ℝ] Slope E F,
      ∀ x, M < ‖x‖ → fderiv ℝ (along Φ u) x = A ∧ ∀ y, fderiv ℝ (Qgraph Φ G c u) (x,y) = B := by
  obtain ⟨M,A,ho⟩ := s.outside
  let L : E × Pair E F →L[ℝ] Slope E F := c •
    (((ContinuousLinearMap.compL ℝ E E F).flip A).comp
      ((ContinuousLinearMap.snd ℝ (Slope E F) (Slope E F)).comp (ContinuousLinearMap.snd ℝ E _)))
  refine ⟨M,A,L,fun x hx => ⟨?_,fun y => ?_⟩⟩
  · have hd := s.base.differentiable (by simp) (x,u x)
    have he := (approx_initial (x := x) hl (show ‖(0:Slope E F)‖ ≤ 0 by simp)).apply_graph
      (by norm_num) hl hd.hasFDerivAt (r := 0) le_rfl (by
        intro w
        rw [(ho (x,u x) hx).1]
        simp)
    rw [zero_mul,(ho (x,u x) hx).1] at he
    apply HasFDerivAt.fderiv
    apply hasFDerivAt_iff_isLittleO.mpr
    apply Asymptotics.IsLittleO.of_bound
    intro ε hε
    simpa only [zero_add] using! he ε hε
  apply HasFDerivAt.fderiv
  apply L.hasFDerivAt.congr_of_eventuallyEq
  have ht : ContinuousAt (fun z : E × Pair E F => ‖z.1‖) (x,y) := by fun_prop
  filter_upwards [ht.eventually (lt_mem_nhds hx)] with z hz
  rw [Qgraph,update,(ho (z.1,u z.1) hz).1,(ho (z.1,u z.1) hz).2,zero_add]
  rfl

theorem skew (hu : ContDiff ℝ n u) (hl : Lip 1 u) :
    Skew (along Φ u) (Qgraph Φ G c u) n (6*a) 1 := by
  have h0 : 0 ≤ 6*a := mul_nonneg (by norm_num) s.nonneg
  have ht := s.base.of_le (show (n:ℕ∞ω) ≤ ↑(n+1 : ℕ) by exact_mod_cast Nat.le_succ n)
  refine ⟨ht.comp (contDiff_id.prodMk hu),s.Qgraph_smooth hu,?_,?_,h0,s.gap,
    s.Qgraph_outside u hl⟩
  · intro x
    exact norm_fderiv_le_of_lip' ℝ (by norm_num) (Eventually.of_forall fun y => s.lip_along hl y x)
  intro x y hy w
  by_cases hd : DifferentiableAt ℝ (Qgraph Φ G c u) (x,y)
  · have hi : HasFDerivAt (fun z => (x,z)) (ContinuousLinearMap.inr ℝ E (Pair E F)) y :=
      (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
    have h := hd.hasFDerivAt.comp (f := fun z => (x,z)) y hi
    have hb := h.le_of_lip' h0 (by
      filter_upwards [continuousAt_id.norm.eventually (gt_mem_nhds
        (show ‖y‖ < 3/2 by linarith))] with z hz
      exact s.Qgraph_lip u x hz.le hy)
    exact ContinuousLinearMap.le_of_opNorm_le _ hb w
  rw [fderiv_zero_of_not_differentiableAt hd,zero_apply,norm_zero]
  exact mul_nonneg h0 (norm_nonneg _)

end Step
end CrossZero.Fiber
