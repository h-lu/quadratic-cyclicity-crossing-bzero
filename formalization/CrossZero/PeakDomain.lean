module

public import CrossZero.PeakCoordinates

@[expose] public section

/-! The positive tail test and allowed interval characterize actual passage
at regular turns near the moving saddle, including close to a lower stop. -/
noncomputable section
open Set Filter Topology Real
open scoped ContDiff
namespace CrossZero.UpperArc.Peak
open Horizontal Saddle
variable {a c v : ℝ} {K : Set BasePoint} {n J N : ℕ}
  {b : Chart K (n+1)} {w : Weight b (N+1)} {x : Family}

namespace Shot
variable (f : Shot w c v a J)

structure Good (x : Family) : Prop where
  valid : w.Valid c x.1 f.ε
  range : x.1.m*f.L x ∈ Ioo 0 1
  upper : Above (x.1.actual c).field (turn c (f.physical x)) (point b c v f.L x)
  regular : w.Regular c (fixedV v) (f.entry x)
  denominator : 0 < w.denominator c (fixedV v) (f.entry x)
  sign : 0 < f.L x
  time : 0 < x.2
  unit : 0 < f.U x
  label_c : ContDiffAt ℝ 8 f.L x
  speed_c : ContDiffAt ℝ 7 f.U x
  entry_c : ContDiffAt ℝ 8 f.f.A x
  tail_c : ContDiffAt ℝ (n+2:ℕ) (w.tail c (fixedV v)) (f.entry x)

lemma good : ∀ᶠ x in 𝓝 (ref a,(0:ℝ)), 0 < x.1.m → 0 < x.2 → f.Good x := by
  have he := f.entry_c.continuousAt.tendsto
  rw [f.entry₀] at he
  have hr := w.denominator_near (Nat.succ_pos _) f.exit f.norm (pos_pos (-a)).le
    (V := fixedV v) f.level.1 contDiffAt_const
  have hi := w.tail_c (Nat.succ_pos _) f.exit f.norm (pos_pos (-a)).le
    (V := fixedV v) contDiffAt_const
  have hm : ContinuousAt (fun x : Family => x.1.m*f.L x) (ref a,0) :=
    continuousAt_fst.fst.fst.mul f.L_c.continuousAt
  have hv : (ref a).m*f.L (ref a,0) < 1 := by simp [ref]
  filter_upwards [continuousAt_fst.eventually f.valid,f.f.flight,he.eventually hr,
    he.eventually (hi.eventually (by simp)),f.L_c.continuousAt.eventually (lt_mem_nhds f.Lp),
    f.U_c.continuousAt.eventually (lt_mem_nhds f.Up),f.f.smooth.eventually (by simp),
    hm.eventually (gt_mem_nhds hv),f.L_c.eventually (by simp),f.U_c.eventually (by simp)]
    with x hx ht hs hc hp hu ha hb hl hu' hm hy
  exact ⟨hx hm,⟨mul_pos hm hp,hb⟩,ht hm hy,hs.1,hs.2.1,hp,hy,hu,hl,hu',ha,hc⟩

namespace Good
variable {f : Shot w c v a J} (h : f.Good x)
include h

lemma domain : reaches c (f.physical x) ↔ f.openAt x :=
  h.upper.reaches.trans (h.valid.ready.first h.range f.level)

lemma positive : reaches c (f.physical x) ↔ 0 < f.tail x :=
  h.upper.reaches.trans (h.valid.real_hit (V := fixedV v) h.range f.level)

lemma zero (hr : ¬ reaches c (f.physical x)) : f.tail x = 0 :=
  h.valid.vanishes h.range (mt h.domain.mpr hr) (fixedV v)

lemma value (hr : reaches c (f.physical x)) :
    (x.1.actual c).FL (f.top x) = b.floor c x.1 + f.tail x := by
  have he := h.upper.hit (h.upper.reaches.mp hr)
  rw [Params.FL,Params.arrival,Params.shot,one_smul]
  change q (hit (x.1.actual c).field (turn c (f.physical x)) Bottom).2 = _
  rw [he]
  exact (h.valid.physical (V := fixedV v) h.range f.level (h.domain.mp hr)).1

lemma speed_pos : 0 < f.speed x := mul_pos (f.weight_pos h.time) h.unit

end Good

def Live (x : Family) := reaches c (f.physical x) ∧ ∀ᶠ y in 𝓝 x, f.Good y

lemma nearby : ∀ᶠ x in 𝓝 (ref a,(0:ℝ)), 0 < x.1.m → 0 < x.2 →
    (∀ᶠ y in 𝓝 x, f.Good y) := by
  filter_upwards [eventually_eventually_nhds.mpr f.good] with x hx hm ht
  filter_upwards [hx,continuousAt_fst.fst.fst.eventually (lt_mem_nhds hm),
    continuousAt_snd.eventually (lt_mem_nhds ht)] with y hy hy' ht'
  exact hy hy' ht'

namespace Live
variable {f : Shot w c v a J} (h : f.Live x)
include h

lemma good : f.Good x := h.2.self_of_nhds

lemma near : ∀ᶠ y in 𝓝 x, f.Live y := by
  have he : ContinuousAt f.entry x := continuousAt_fst.prodMk h.good.label_c.continuousAt
  have hc : ContinuousAt f.tail x := h.good.tail_c.continuousAt.comp (f := f.entry) he
  filter_upwards [eventually_eventually_nhds.mpr h.2,
    hc.eventually (lt_mem_nhds (h.good.positive.mp h.1))] with y hy ht
  exact ⟨hy.self_of_nhds.positive.mpr ht,hy⟩

lemma value : (x.1.actual c).FL (f.top x) = b.floor c x.1 + f.tail x := h.good.value h.1

lemma openAt : f.openAt x := h.good.domain.mp h.1

lemma positive : 0 < f.tail x := h.good.positive.mp h.1

end Live
end Shot
end CrossZero.UpperArc.Peak
