module

public import CrossZero.PathTangent

@[expose] public section

/-! Uniform sign at bounded high turns, allowing all drifts between
zero and r² and all parameters g in a fixed compact interval. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Transition
open Horizontal UpperArc
variable {a b c h r v t y u g δ s β ε γ ξ θ Q : ℝ} {p : Settings}
open Saddle Melnikov.Base

abbrev TestPoint := (ℝ × ℝ × ℝ) × ℝ

def turnMap (c : ℝ) (x : TestPoint) : Params × ℝ := (vary c x.1.1 x.1.2.1 x.2,x.1.2.2)
def turnValue (c : ℝ) (x : TestPoint) := (turnMap c x).1.f (turnMap c x).2

lemma turnMap_c (c : ℝ) : ContDiff ℝ 2 (turnMap c) := by
  unfold turnMap vary params;fun_prop

lemma turnMap_zero (c g β Q : ℝ) : turnMap c ((g,β,Q),0) = (0,Q) := by
  simp [turnMap]

lemma finite_pos (hc : 0 < c) (g β : ℝ) (hQ : 64 ≤ Q) :
    ∀ᶠ x in 𝓝 ((g,β,Q),(0:ℝ)), 0 < x.2 → (turnMap c x).1.openTurn x.1.2.2 ∧
      0 < turnValue c x := by
  have h := (open_zero hQ).f_joint_smooth
  have ho := (open_zero hQ).eventually_joint
  rw [← turnMap_zero c g β Q] at h ho
  have ha : ContDiffAt ℝ 2 (turnValue c) ((g,β,Q),0) :=
    (h.of_le (by simp : (2:ℕ∞ω) ≤ ↑(⊤:ℕ∞))).comp _ (f := turnMap c)
      (turnMap_c c).contDiffAt
  obtain ⟨R,h₁,h₂,h₃⟩ := factor_last (n := 0) ha
  have hp : 0 < R ((g,β,Q),0) :=
    h₁.trans_gt ((jet_apply hQ (vary_zero c g β) (vary_d c g β)).deriv.trans_gt
      (jet_pos hQ hc))
  filter_upwards [h₃,h₂.continuousAt.eventually (lt_mem_nhds hp),
    (turnMap_c c).continuous.continuousAt.eventually ho,
    (show ContinuousAt (fun x : TestPoint => ((0:Params),x.1.2.2)) ((g,β,Q),0) by
      fun_prop).eventually (open_zero hQ).eventually_joint] with x hx hr he hq hm
  refine ⟨he,?_⟩
  rw [hx]
  have hz : turnValue c (x.1,0) = 0 := by
    change (vary c x.1.1 x.1.2.1 0).f x.1.2.2 = 0
    rw [vary_zero]
    exact sub_eq_zero.mpr (Params.reversible_identity rfl rfl rfl hq.passes)
  rw [hz,zero_add]
  exact mul_pos hm hr

end CrossZero.Transition
