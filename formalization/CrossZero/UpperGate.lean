module

public import CrossZero.EquatorRatio

@[expose] public section

/-! A common interface for the upper endpoints, independent of
the parameter used to measure the length of the upper flight. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc
open Horizontal Saddle
variable {a k c v Q ε l r t d : ℝ} {K : Set BasePoint} {n N : ℕ}
    {b : Chart K (n+1)} {w : Weight b (N+1)} {p : Settings}

structure Gate (w : Weight b (N+1)) (c v : ℝ) (p : Settings) (Q l : ℝ) : Prop where
  active : ∃ ε, w.Valid c p ε ∧ v ∈ Ioc 0 ε
  sign : 0 < l
  range : p.m*l ∈ Ioo 0 1
  upper : Above (p.actual c).field (upperTurn p.δ Q) (b.read c p (p.m*l) v)
  regular : w.Regular c (fixedV v) (p,l)
  denominator : 0 < w.denominator c (fixedV v) (p,l)
  tail_c : ContDiffAt ℝ (n+2:ℕ) (w.tail c (fixedV v)) (p,l)
  trans : 0 < ((p.actual c).field.eval (0,b.floor c p+w.tail c (fixedV v) (p,l)-1)).1

structure Station (w : Weight b (N+1)) (c v a k : ℝ) : Prop where
  exit : Exit b c (atLimit a k)
  norm : 0 < w.normValue c (atLimit a k)
  valid : ∃ ε, v ∈ Ioc 0 ε ∧ ∀ᶠ p in 𝓝 (atLimit a k), 0 < p.m → w.Valid c p ε

lemma Station.level (h : Station w c v a k) : 0 < v := h.valid.choose_spec.1.1

set_option maxHeartbeats 500000 in
lemma Station.near (h : Station w c v a k) (hl : 0 ≤ l) :
    ∀ᶠ x : Foot in 𝓝 (atLimit a k,l), 0 < x.1.m → 0 < x.2 → ∀ Q,
      Above (x.1.actual c).field (upperTurn x.1.δ Q)
        (b.read c x.1 (x.1.m*x.2) v) → Gate w c v x.1 Q x.2 := by
  have hi := w.tail_c (Nat.succ_pos _) h.exit h.norm hl (V := fixedV v) contDiffAt_const
  have hr := w.denominator_near (Nat.succ_pos _) h.exit h.norm hl (V := fixedV v)
    h.level contDiffAt_const
  let z (x : Foot) : Plane := (0,b.floor c x.1+w.tail c (fixedV v) x-1)
  have h₁ := Params.field_continuous.continuousAt.comp
    (f := fun x : Foot => x.1.actual c) (x := (atLimit a k,l))
    ((actual_c (r := 1) c).continuous.continuousAt.comp continuousAt_fst)
  have hz : ContinuousAt z (atLimit a k,l) :=
    continuousAt_const.prodMk (((h.exit.floor_c.continuousAt.comp (x := (atLimit a k,l)) (f := @Prod.fst Settings ℝ)
      continuousAt_fst).add hi.continuousAt).sub continuousAt_const)
  have hv : ContinuousAt (fun x : Foot => ((x.1.actual c).field.eval (z x)).1)
      (atLimit a k,l) := (continuousAt_quadField_eval_comp h₁ hz).fst
  have he : w.tail c (fixedV v) (atLimit a k,l) = 0 := by
    rw [w.split]
    simp
  have hp : 0 < (((atLimit a k).actual c).field.eval (z (atLimit a k,l))).1 := by
    simp [actual_limit,Params.field,Y_eval,z,h.exit.floor_zero,he,q]
  obtain ⟨ε,hε,hh⟩ := h.valid
  have hm : ContinuousAt (fun x : Foot => x.1.m*x.2) (atLimit a k,l) :=
    continuousAt_fst.fst.fst.mul continuousAt_snd
  filter_upwards [continuousAt_fst.eventually hh,hi.eventually (by simp),hr,
    hv.eventually (lt_mem_nhds hp),hm.eventually (gt_mem_nhds (show (atLimit a k).m*l < 1 by simp))]
    with x hx hc hr' ht hu hm' hl' Q hq
  exact ⟨⟨ε,hx hm',hε⟩,hl',⟨mul_pos hm' hl',hu⟩,hq,hr'.1,hr'.2.1,hc,ht⟩

def HitAt (p : Settings) (c Q : ℝ) :=
  Reaches (p.actual c).field (upperTurn p.δ Q) Bottom

namespace Gate
variable (h : Gate w c v p Q l)
include h
lemma ratio : 0 < p.m := h.active.choose_spec.1.ready.ratio
lemma scale : 0 < c := h.active.choose_spec.1.ready.scale
lemma domain : HitAt p c Q ↔ allowed b c p (p.m*l) 1 :=
  h.upper.reaches.trans (h.active.choose_spec.1.ready.first h.range h.active.choose_spec.2)
lemma positive : HitAt p c Q ↔ 0 < w.tail c (fixedV v) (p,l) :=
  h.upper.reaches.trans (h.active.choose_spec.1.real_hit (V := fixedV v) h.range h.active.choose_spec.2)
lemma value (hr : HitAt p c Q) :
    (p.actual c).FL Q = b.floor c p+w.tail c (fixedV v) (p,l) := by
  have he := h.upper.hit (h.upper.reaches.mp hr)
  rw [Params.FL,Params.arrival,Params.shot,one_smul]
  change q (hit (p.actual c).field (upperTurn p.δ Q) Bottom).2 = _
  rw [he]
  exact (h.active.choose_spec.1.physical (V := fixedV v) h.range h.active.choose_spec.2
    (h.domain.mp hr)).1

lemma clear (hr : HitAt p c Q) :
    CrossZero.Clear (p.actual c).field (upperTurn p.δ Q) := by
  have hf := h.active.choose_spec.1.ready.clear h.range h.active.choose_spec.2 (h.domain.mp hr)
  obtain ⟨R,hR,γ,hd,h0,he,hn⟩ := h.upper
  exact hf.prepend hR hd h0 he fun t ht hh => by linarith [hn t ht,hh.2]

lemma transverse (hr : HitAt p c Q) (hq : 0 < Q) : (p.actual c).transShot 1 Q := by
  refine ⟨hq.ne',one_ne_zero,?_,?_⟩
  · rw [one_smul];exact h.clear hr
  have he : (p.actual c).shot 1 Q =
      (((p.actual c).shot 1 Q).1,(0,b.floor c p+w.tail c (fixedV v) (p,l)-1)) := by
    have hs := Params.shot_spec (p := p.actual c) (Q := Q) (σ := 1) (by rw [one_smul];exact hr)
    exact hs.eq_hit.trans (congrArg (fun t => ((p.actual c).shot 1 Q |>.1,
      (0,t-1))) (h.value hr))
  rw [he];exact h.trans

end Gate
end CrossZero.UpperArc
