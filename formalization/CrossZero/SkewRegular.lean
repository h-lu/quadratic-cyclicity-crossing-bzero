module

public import CrossZero.SkewJet

@[expose] public section

/-! Smooth dependence of bounded sections under iterated transport,
with the exact finite-order gap condition. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Fiber

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  {C ρ R : ℝ} {f : E → E} {Q : E × F × F → F}

variable [NormedSpace ℝ E] [NormedSpace ℝ F] {n : ℕ} {u : E → F}

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
lemma solve_bound [CompleteSpace F] (hf : Continuous f) (hQ : Continuous Q)
    (h0 : 0 ≤ ρ) (h1 : ρ < 1) (hC : 0 ≤ C)
    (hb : ∀ x, ‖Q (x,0,0)‖ ≤ C) (hl : ∀ x, Lip ρ (fun v => Q (x,v))) :
    ∃ u, (∀ x, ‖u x‖ ≤ C/(1-ρ)) ∧ Continuous u ∧ Solves f Q u := by
  let T (g : E → F) (x : E) := Q (x,g x,g (f x))
  let S := C/(1-ρ)
  have hs : 0 ≤ S := div_nonneg hC (by linarith)
  let D (g : E → F) := (∀ x, ‖g x‖ ≤ S) ∧ Continuous g
  have hc (g : E → F) (hg : D g) : D (T g) := by
    refine ⟨fun x => ?_,hQ.comp (continuous_id.prodMk (hg.2.prodMk (hg.2.comp hf)))⟩
    have h := hl x (g x,g (f x)) 0
    rw [sub_zero] at h
    have he : (1-ρ)*S = C := mul_div_cancel₀ _ (by linarith)
    refine (norm_le_norm_sub_add (T g x) (Q (x,0,0))).trans
      ((add_le_add (h.trans (mul_le_mul_of_nonneg_left (pair_le (hg.1 x) (hg.1 (f x))) h0))
        (hb x)).trans ?_)
    linarith
  obtain ⟨g,hg,he⟩ := iteration (D := D) (T := T) h0 h1 hC
    ⟨fun x => by simpa using hs,continuous_const⟩ hb hc
    (fun g k _ _ c _ h x => (hl x _ _).trans (mul_le_mul_of_nonneg_left
      (pair_le (h x) (h (f x))) h0))
    (fun g k hg hk => ⟨fun x => le_of_tendsto (hk.tendsto_at x).norm
      (Eventually.of_forall fun n => (hg n).1 x),
      hk.continuous (Eventually.of_forall fun n => (hg n).2).frequently⟩)
  exact ⟨g,hg.1,hg.2,he⟩

namespace Skew
variable (s : Skew f Q (n+1) ρ R)
include s

lemma improve (he : Solves f Q u) (hb : ∀ x, ‖u x‖ ≤ R)
    {L : ℝ} (hL : 0 ≤ L) (hl : Lip L u) {K : E → Slope E F}
    (hk : Solves f (stepJet f Q u) K) (hK : ∀ x, ‖K x‖ ≤ C)
    {c : ℝ} (hc : 0 ≤ c) (hp : ∀ x, Approx u (K x) x c) (x : E) :
    Approx u (K x) x (c*(2*ρ)) := by
  have hf := (s.base.differentiable (by simp) x).hasFDerivAt
  have h1 := (hp (f x)).comp (approx_exact hf) s.base_lip
    (by norm_num) hc (hK (f x))
  rw [mul_zero,add_zero] at h1
  have h2 := ((hp x).weaken (show c ≤ c*2 by linarith)).pair h1
  have hm : Lip (L*2) (fun y => (u y,u (f y))) := by
    intro y z
    rw [Prod.norm_def,mul_assoc]
    exact max_le ((hl _ _).trans (mul_le_mul_of_nonneg_left
      (by linarith [norm_nonneg (y-z)]) hL)) ((hl _ _).trans
      (mul_le_mul_of_nonneg_left (s.base_lip y z) hL))
  have h3 := h2.apply_graph (by positivity) hm
    (s.smooth.differentiable (by simp) (x,u x,u (f x))).hasFDerivAt
    s.nonneg (s.shrink x _ (pair_le (hb x) (hb (f x))))
  have h4 : (fun y => Q (y,u y,u (f y))) = u := (funext he).symm
  rw [h4,show ρ*(c*2) = c*(2*ρ) by ring] at h3
  rw [hk x]
  exact h3

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem deriv_solves (he : Solves f Q u) (hb : ∀ x, ‖u x‖ ≤ R)
    (hu : ContDiff ℝ n u) :
    Differentiable ℝ u ∧ Continuous (fderiv ℝ u) ∧ Solves f (stepJet f Q u) (fderiv ℝ u) ∧
      ∃ C, ∀ x, ‖fderiv ℝ u x‖ ≤ C := by
  obtain ⟨L,hL,hl⟩ := s.sol_lip he hb
  obtain ⟨M,hM,hm⟩ := s.bound
  have h0 := mul_nonneg (by norm_num : (0:ℝ) ≤ 2) s.nonneg
  have h1 (x : E) : ‖stepJet f Q u (x,0,0)‖ ≤ M :=
    (jet_zero (fderiv ℝ f x) (fderiv ℝ Q (x,u x,u (f x)))).trans
      (hm x _ (pair_le (hb x) (hb (f x))))
  obtain ⟨K,hK,hcont,hk⟩ := solve_bound s.base.continuous
    (stepJet_smooth s.base s.smooth hu).continuous h0 s.small hM h1 (s.jet_lip' hb)
  let C := M/(1-2*ρ)
  have hC : 0 ≤ C := div_nonneg hM (sub_nonneg.mpr s.small.le)
  have h (j : ℕ) (x : E) : Approx u (K x) x ((L+C)*(2*ρ)^j) := by
    induction j generalizing x with
    | zero => rw [pow_zero,mul_one]; exact approx_initial hl (hK x)
    | succ j ih =>
      rw [pow_succ,← mul_assoc]
      exact s.improve he hb hL hl hk hK (by positivity) ih x
  have hx (x) := approx_iff (fun j => h j x) h0 s.small
  rw [show fderiv ℝ u = K from funext fun x => (hx x).fderiv]
  exact ⟨fun x => (hx x).differentiableAt,hcont,hk,C,hK⟩

end Skew

theorem Skew.regular [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (s : Skew f Q n ρ R) (he : Solves f Q u) (hb : ∀ x, ‖u x‖ ≤ R)
    (hc : Continuous u) : ContDiff ℝ n u := by
  induction n generalizing F ρ R with
  | zero => exact contDiff_zero.mpr hc
  | succ n ih =>
    have hu := ih s.lower he hb hc
    obtain ⟨hd,hct,hg,C,hC⟩ := s.deriv_solves he hb hu
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨hd,by simp,ih (s.next hb hu C) hg hC hct⟩

end CrossZero.Fiber
