module

public import CrossZero.PathThresholds

@[expose] public section

/-! At any bounded high turn the first variation along our path
is strictly positive. The Lotka–Volterra tangent cancels exactly. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Transition
open Horizontal UpperArc
variable {a b c h r v t y u g δ s β ε γ ξ θ Q : ℝ} {p : Settings}
open Melnikov.Base

def lv (r : ℝ) : Params := (0,0,r,-r,0)
def jet (Q : ℝ) := fderiv ℝ (fun z : Params × ℝ => z.1.f z.2) (0,Q)

lemma lv_zero : lv 0 = 0 := by ext <;>simp [lv]
lemma lv_closed (hQ : 64 ≤ Q) : ∀ᶠ a in 𝓝 (0:ℝ), (lv a).f Q = 0 := by
  have ht : Tendsto lv (𝓝 0) (𝓝 0) := by
    rw [← lv_zero];exact (show Continuous lv by unfold lv;fun_prop).continuousAt
  filter_upwards [ht.eventually Params.LV.eventually_flat,
    (ht.prodMk_nhds tendsto_const_nhds).eventually (open_zero hQ).eventually_joint]
    with a hf ho
  by_cases ha : a = 0
  · rw [ha,lv_zero];exact (root_zero hQ).2.2
  have h : (lv a).phaseDefect = 0 := by
    rw [Params.phaseDefect_zero_iff]
    exact ⟨by change -a = -a*q₀ 0;norm_num [q₀],Or.inr Bstar_zero.symm⟩
  exact Params.LV.closed (Params.LV.locus_of_phase
    (by change 0 < (1:ℝ)+4*0;norm_num) h ha) hf rfl (by linarith) ho

lemma jet_apply {p : ℝ → Params} {u : Params} (hQ : 64 ≤ Q) (hp : p 0 = 0)
    (hd : HasDerivAt p u 0) : HasDerivAt (fun r => (p r).f Q) (jet Q (u,0)) 0 := by
  have hh : HasFDerivAt (fun z : Params × ℝ => z.1.f z.2) (jet Q) (p 0,Q) := by
    rw [hp];exact ((open_zero hQ).f_joint_smooth.differentiableAt (by simp)).hasFDerivAt
  exact hh.comp_hasDerivAt (f := fun r => (p r,Q)) 0 (hd.prodMk (hasDerivAt_const _ Q))

lemma jet_lv (hQ : 64 ≤ Q) : jet Q (lv 1,0) = 0 := by
  have hh := hasDerivAt_const (0:ℝ) (0:ℝ)
  have hi := hasDerivAt_id' (0:ℝ)
  have hd : HasDerivAt lv (lv 1) 0 := hh.prodMk (hh.prodMk (hi.prodMk (hi.neg.prodMk hh)))
  have he := (jet_apply hQ lv_zero hd).congr_of_eventuallyEq
    (f₁ := fun _ => (0:ℝ)) ((lv_closed hQ).mono fun _ h => h.symm)
  exact he.unique (hasDerivAt_const _ _)

def velocityP (c : ℝ) : Params := (0,0,c,-μ*c,0)
lemma jet_pos (hQ : 64 ≤ Q) (hc : 0 < c) : 0 < jet Q (velocityP c,0) := by
  have hb := velocity_neg (D := 0) hQ (half_pos (Melnikov.floor_pos Q)).le
  have he : (velocityP c,(0:ℝ)) =
      c • (lv 1,(0:ℝ)) + (-c/10) • (Melnikov.Base.direction 0,(0:ℝ)) := by
    ext <;>simp [velocityP,lv,Melnikov.Base.direction,μ];ring
  rw [he,map_add,map_smul,map_smul,jet_lv hQ,smul_zero,zero_add,smul_eq_mul]
  exact mul_pos_of_neg_of_neg (by linarith) hb

def vary (c g β r : ℝ) := params (c*r) g (r^2*β)

@[simp] lemma vary_zero (c g β : ℝ) : vary c g β 0 = 0 := by ext <;>simp [vary,params]
lemma vary_d (c g β : ℝ) : HasDerivAt (vary c g β) (velocityP c) 0 := by
  have h := hasDerivAt_id' (0:ℝ)
  have h₁ := h.const_mul c
  have h₂ := h₁.pow 2
  have h₃ := (h.pow 2).mul_const β
  have h₄ := (h₂.mul_const g).prodMk (h₂.neg.prodMk (h₁.prodMk
    ((h₁.const_mul (-μ)).prodMk h₃)))
  refine h₄.congr_deriv ?_
  simp [velocityP]

end CrossZero.Transition
