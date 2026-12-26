module

public import CrossZero.UpperDuration

@[expose] public section

/-! The entrance label as a smooth function of all scaled data,
including on the zero-scale face. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc
open Horizontal Saddle
variable {n : ℕ} {K : Set BasePoint} {v c a k s T M : ℝ} {b : Chart K n}

def lift (q : Triple) : Family := (Section.embed q,q.2)
@[fun_prop] lemma lift_c {r : ℕ∞ω} : ContDiff ℝ r lift := Section.embed_c.prodMk contDiff_snd

def Q (c : ℝ) (x : Family) := x.2/(c*x.1.m)^2
def turn (c : ℝ) (x : Family) := upperTurn x.1.δ (Q c x)
def point (b : Chart K n) (c v : ℝ) (L : Family → ℝ) (x : Family) :=
  b.read c x.1 (x.1.m*L x) v

structure Entrance (b : Chart K n) (c v a k T : ℝ) (L : Family → ℝ) : Prop where
  reg : Regular k T
  smooth : ContDiffAt ℝ (n+1:ℕ) L (atLimit a k,T)
  baseEq : ∀ᶠ q : Triple in 𝓝 ((a,k),T), L (lift q) = foot q.1.1 q.1.2 q.2
  trajectory : ∀ᶠ x : Family in 𝓝 (atLimit a k,T), 0 < x.1.m →
    Above (x.1.actual c).field (turn c x) (point b c v L x)

set_option maxHeartbeats 500000 in
theorem Section.Cut.entrance (h : Section.Cut b c v a k T s) (hc : 0 < c) :
    ∃ L, Entrance b c v a k T L := by
  obtain ⟨τ,he,ht,hτ⟩ := h.duration
  let L (x : Family) := Section.label b c x.1 (trial c (x,τ x))
  have hi : ContDiffAt ℝ (n+1:ℕ) (fun x => (x,τ x)) (atLimit a k,T) :=
    contDiffAt_id.prodMk ht
  have ht' := hi.continuousAt.tendsto
  simp only [he] at ht'
  refine ⟨L,h.reg,?_,?_,?_⟩
  · have hh : (trial c ((atLimit a k,T),s)).1 < 0 := by
      rw [trial_limit c h.reg h.part];exact h.reg.trace_left a h.part.1
    have hf := (Section.label_c b c (atLimit a k) hh).comp
      ((atLimit a k,T),s) (f := Section.evaluate c) h.eval_c
    exact (show ContDiffAt ℝ (n+1:ℕ) _ ((atLimit a k,T),τ (atLimit a k,T)) by
      rw [he];exact hf).comp (atLimit a k,T) (f := fun x => (x,τ x)) hi
  · have hl : Tendsto (fun q : Triple => (q,τ (lift q))) (𝓝 ((a,k),T)) (𝓝 (((a,k),T),s)) := by
      rw [← he]
      exact continuousAt_id.prodMk (ht.continuousAt.comp (f := lift) (lift_c (r := 1)).continuous.continuousAt)
    exact hl.eventually h.label_near
  · filter_upwards [ht'.eventually (h.actual_near hc),hτ] with x hx hx' hm
    have hh := (hx hm).2
    rw [hx'] at hh
    exact hh

namespace Entrance
variable {L : Family → ℝ} (e : Entrance b c v a k T L)
include e

lemma value : L (atLimit a k,T) = foot a k T := e.baseEq.self_of_nhds

lemma slope : lastD L (atLimit a k,T) = -foot a k T*cubic a k (foot a k T)*(1/base k T) := by
  have he := (show ContinuousAt (fun t : ℝ => ((a,k),t)) T by fun_prop).eventually e.baseEq
  exact (lastD_eq e.smooth).unique ((e.reg.foot_deriv a).congr_of_eventuallyEq he)

lemma slope_neg : lastD L (atLimit a k,T) < 0 := by
  rw [e.slope]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos (e.reg.foot_pos a))
    (cubic_pos _ _ e.reg.E_pos)) (one_div_pos.mpr e.reg.2)

lemma nearby : ∀ᶠ x : Family in 𝓝 (atLimit a k,T), 0 < L x ∧ lastD L x < 0 ∧
    ContDiffAt ℝ (n+1:ℕ) L x ∧ (0 < x.1.m →
    x.1.m*L x ∈ Ioo (0:ℝ) 1 ∧ Above (x.1.actual c).field (turn c x) (point b c v L x)) := by
  have hp := e.value.symm ▸ e.reg.foot_pos a
  have hu := continuousAt_fst.fst.fst.mul e.smooth.continuousAt
  filter_upwards [e.smooth.continuousAt.eventually (lt_mem_nhds hp),
    (lastD_smooth e.smooth).continuousAt.eventually (gt_mem_nhds e.slope_neg),
    e.smooth.eventually (by simp),hu.eventually (gt_mem_nhds
      (show (atLimit a k).m*L (atLimit a k,T) < 1 by simp)),e.trajectory] with x hx hd hs hh ht
  exact ⟨hx,hd,hs,fun hm => ⟨⟨mul_pos hm hx,hh⟩,ht hm⟩⟩

end Entrance

theorem entrances (b : Chart (outer M) n) (hM : 1 ≤ M) (hp : ‖atLimit a k‖ < M)
    (h : Regular k T) :
    ∀ᶠ c in 𝓝[>] (0:ℝ), ∀ᶠ v in 𝓝[>] (0:ℝ), ∃ L, Entrance b c v a k T L := by
  filter_upwards [Section.sections b hM hp h,self_mem_nhdsWithin] with c he hc
  exact he.mono fun v hv => hv.choose_spec.entrance hc

end CrossZero.UpperArc
