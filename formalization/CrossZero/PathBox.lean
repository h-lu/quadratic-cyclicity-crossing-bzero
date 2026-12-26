module

public import CrossZero.PathOffsets

@[expose] public section

/-! A fixed rectangle of distances and parameters in the saddle chart.
All facts refer to the actual family, including the boundary t=0. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Transition
open Horizontal UpperArc
variable {a b c h r v t y u g δ s β ε γ ξ θ Q : ℝ} {p : Settings}
open Saddle
variable {x : Full} {z : Arg}
open Metric

lemma small_rect {W : Full → Prop} (h : ∀ᶠ x in 𝓝 (0:Full), W x) :
    ∃ η > 0, ∀ r t g δ : ℝ, |r| ≤ η → |t| ≤ η → |g| ≤ η → |δ| ≤ η →
      W (atPath r t g δ) := by
  obtain ⟨η,hη,he⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  exact ⟨η,hη,fun r t g δ hr ht hg hd => he (show atPath r t g δ ∈ closedBall (0:Full) η by
    simp [atPath,Prod.norm_def,hr,ht,hg,hd])⟩

namespace Setup
variable (P : Setup)

structure Good (P : Setup) (A Q : ℝ) (x : Full) : Prop where
  smooth : ContDiffAt ℝ 7 P.F x
  drift : 0 < lastD P.F x
  rising : ContinuousAt P.rise x
  AR_c : ContinuousAt P.AR x.1
  TR_c : ContinuousAt P.TR x.1
  logLaw : 0 < x.1.1.1 → P.LogLaw x.1
  ratio : 0 < x.1.1.1 → P.TL x.1 < 1/2*P.TR x.1
  low : 0 < x.1.1.1 → 0 ≤ x.2 → -P.TR x.1 + A*x.2 < P.F x
  high : 0 < x.1.1.1 → 0 ≤ x.2 → P.F x < -P.TR x.1/2 + 4*A*x.2
  direction : 0 < x.1.1.1 → 0 ≤ x.2 → P.F x ≤ 0 → Dg P.F x < 0
  passage : 0 < x.1.1.1 → 0 < x.1.1.2 → Q < P.top x ∧ P.Live x
  tip : 0 < x.1.1.1 → x.1.1.2 = 0 → 0 < P.rise x

lemma near (Q : ℝ) : ∃ A > 0, ∀ᶠ x in 𝓝 (0:Full), P.Good A Q x := by
  obtain ⟨u⟩ := P.coefficient
  have h₀ := u.positive
  let A := u.U 0/2
  have ha : 0 < A := half_pos h₀
  have hu : A < u.U 0 := half_lt_self h₀
  have hv : u.U 0 < 4*A := by unfold A;linarith
  refine ⟨A,ha,?_⟩
  filter_upwards [P.F_smooth.eventually (by simp),
    (lastD_smooth (n := 6) P.F_smooth).continuousAt.eventually (lt_mem_nhds P.F_drift),
    P.rise_c,continuousAt_fst.eventually (P.AR_smooth.eventually (by simp)),
    continuousAt_fst.eventually (P.TR_smooth.eventually (by simp)),
    continuousAt_fst.eventually P.logs,continuousAt_fst.eventually (P.ratio
      (by norm_num : (0:ℝ) < 1/2)),P.less,P.live Q,u.identity,
    u.smooth.continuousAt.eventually (lt_mem_nhds hu),u.smooth.continuousAt.eventually
      (gt_mem_nhds hv)] with x hs hd hi hc ht hl hr hg hp he h₁ h₂
  refine ⟨hs,hd,hi.1,hc.continuousAt,ht.continuousAt,hl,hr,?_,?_,hg,hp,hi.2⟩
  · intro hm hδ
    rw [he]
    linarith [(hl hm).tl,mul_le_mul_of_nonneg_left h₁.le hδ]
  intro hm hδ
  rw [he]
  linarith [hr hm,mul_le_mul_of_nonneg_left h₂.le hδ]

structure Box (P : Setup) (Q A η : ℝ) : Prop where
  a : 0 < A
  size : 0 < η
  good : ∀ r t g δ : ℝ, r ∈ Icc 0 η → t ∈ Icc 0 η → |g| ≤ η → δ ∈ Icc 0 η →
    P.Good A Q (atPath r t g δ)

lemma box (Q : ℝ) : ∃ A η, P.Box Q A η := by
  obtain ⟨A,hA,he⟩ := P.near Q
  obtain ⟨η,hη,hh⟩ := small_rect he
  exact ⟨A,η,hA,hη,fun r t g δ hr ht hg hd => hh _ _ _ _
    (by rw [abs_of_nonneg hr.1];exact hr.2)
    (by rw [abs_of_nonneg ht.1];exact ht.2) hg (by rw [abs_of_nonneg hd.1];exact hd.2)⟩

end Setup
end CrossZero.Transition
