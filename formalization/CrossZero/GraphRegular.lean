module

public import CrossZero.GraphJetRegular

@[expose] public section

/-! Smoothness of a nonlinear invariant graph with one prescribed
growth bound for the base. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Fiber

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F]
  {n : ℕ} {a c : ℝ} {Φ : E × F → E} {G : E × F → F} {u : E → F}

lemma Approx.add_scaled {f g : E → F} {A B : E →L[ℝ] F} {b : ℝ} {x : E}
    (h : Approx f A x a) (k : Approx g B x b) (hc : 0 ≤ c) :
    Approx (fun y => f y + c • g y) (A + c • B) x (a+c*b) := by
  intro ε hε
  let t := ε/(1+c)
  have ht : 0 < t := div_pos hε (by positivity)
  have he : t*(1+c) = ε := div_mul_cancel₀ _ (by positivity)
  filter_upwards [h _ ht,k _ ht] with y hy hy'
  rw [add_apply,smul_apply,add_sub_add_comm,add_sub_add_comm,← smul_sub,← smul_sub]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_of_nonneg hc]
  refine (add_le_add hy (mul_le_mul_of_nonneg_left hy' hc)).trans_eq ?_
  linear_combination ‖y-x‖*he

namespace Step
variable (s : Step Φ G c a n)
include s

lemma solve_jet [CompleteSpace F] (hu : ContDiff ℝ n u) (hl : Lip 1 u) :
    ∃ K, (∀ x, ‖K x‖ ≤ 1) ∧ Continuous K ∧ Solves (along Φ u) (Qgraph Φ G c u) K := by
  let T (K : E → Slope E F) (x : E) := Qgraph Φ G c u (x,K x,K (along Φ u x))
  let D (K : E → Slope E F) := (∀ x, ‖K x‖ ≤ 1) ∧ Continuous K
  have h0 := mul_nonneg (by norm_num : (0:ℝ) ≤ 6) s.nonneg
  have hs (K) (hK : D K) : D (T K) :=
    ⟨fun x => s.Qgraph_bound u x (pair_le (hK.1 x) (hK.1 _)),
      (s.Qgraph_smooth hu).continuous.comp (continuous_id.prodMk
        (hK.2.prodMk (hK.2.comp (s.lip_along hl).cont)))⟩
  obtain ⟨K,hK,he⟩ := iteration (D := D) (T := T) h0 s.small zero_le_one
    ⟨fun _ => by simp,continuous_const⟩
    (fun x => s.Qgraph_bound u x (by simp)) hs
    (fun U V hU hV r _ h x =>
      (s.Qgraph_lip u x ((pair_le (hU.1 x) (hU.1 _)).trans (by norm_num))
        (pair_le (hV.1 x) (hV.1 _))).trans
        (mul_le_mul_of_nonneg_left (pair_le (h x) (h (along Φ u x))) h0))
    (fun _ _ hg hk => ⟨fun x => le_of_tendsto (hk.tendsto_at x).norm
      (Eventually.of_forall fun n => (hg n).1 x),
      hk.continuous (Eventually.of_forall fun n => (hg n).2).frequently⟩)
  exact ⟨K,hK.1,hK.2,he⟩

lemma graph_improve {K : E → Slope E F} {r : ℝ} (hl : Lip 1 u)
    (he : ∀ x, u x = graphOp Φ G c u x)
    (hK : ∀ x, ‖K x‖ ≤ 1) (hk : Solves (along Φ u) (Qgraph Φ G c u) K)
    (hr : 0 ≤ r) (hp : ∀ x, Approx u (K x) x r) (x : E) :
    Approx u (K x) x (r*(6*a)) := by
  have hg := (hp x).apply_graph hr hl (s.smooth.differentiable (by simp) (x,u x)).hasFDerivAt
    s.nonneg (fun w => by
      simpa [Prod.norm_def] using (fderiv ℝ G (x,u x)).le_of_opNorm_le (s.contraction _) (0,w))
  have hf := (hp x).apply_graph hr hl (s.base.differentiable (by simp) (x,u x)).hasFDerivAt
    (by norm_num : (0:ℝ) ≤ 2) (fun w => by
      simpa [Prod.norm_def] using (fderiv ℝ Φ (x,u x)).le_of_opNorm_le (s.base_bound _) (0,w))
  have hu := (hp (along Φ u x)).comp (f := along Φ u) hf (s.lip_along hl)
    (by norm_num) hr (hK _)
  have hh := (hg.add_scaled hu s.scale).weaken (show a*r+c*(r*2+1*(2*r)) ≤ r*(6*a) by
    nlinarith [mul_le_mul_of_nonneg_right s.coeff hr,mul_nonneg s.nonneg hr])
  have hD : K x = (fderiv ℝ G (x,u x)).comp (graphD (K x)) + c •
      ((K (along Φ u x)).comp ((fderiv ℝ Φ (x,u x)).comp (graphD (K x)))) := by
    exact hk x
  change Approx (graphOp Φ G c u) _ x _ at hh
  rw [← funext he] at hh
  rw [hD]
  exact hh

lemma lower {m : ℕ} (h : n = m+1) : Step Φ G c a m := by
  subst n
  have hle : ((m+1:ℕ) : ℕ∞ω) ≤ ↑(m+1+1 : ℕ) := by exact_mod_cast Nat.le_succ (m+1)
  exact ⟨s.base.of_le hle,s.smooth.of_le hle,s.base_bound,s.contraction,s.value,s.scale,
    s.coeff,lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.le_succ m))
      (mul_nonneg (by norm_num) s.nonneg)) s.gap,s.outside⟩

theorem regular [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (hl : Lip 1 u)
    (he : ∀ x, u x = graphOp Φ G c u x) : ContDiff ℝ (n+1 : ℕ) u := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hu : ContDiff ℝ n u := by
      cases n with
      | zero => exact contDiff_zero.mpr hl.cont
      | succ m => exact ih m (Nat.lt_succ_self m) (s.lower rfl)
    obtain ⟨K,hK,hcont,hk⟩ := s.solve_jet hu hl
    have h0 := mul_nonneg (by norm_num : (0:ℝ) ≤ 6) s.nonneg
    have h (j : ℕ) (x : E) : Approx u (K x) x ((1+1)*(6*a)^j) := by
      induction j generalizing x with
      | zero => rw [pow_zero,mul_one]; exact approx_initial hl (hK x)
      | succ j hj =>
        rw [pow_succ,← mul_assoc]
        exact s.graph_improve hl he hK hk (by positivity) hj x
    have hd (x) := approx_iff (fun j => h j x) h0 s.small
    rw [Nat.cast_add,Nat.cast_one,contDiff_succ_iff_fderiv,
      show fderiv ℝ u = K from funext fun x => (hd x).fderiv]
    exact ⟨fun x => (hd x).differentiableAt,by simp,(s.skew hu hl).regular hk hK hcont⟩

end Step
end CrossZero.Fiber
