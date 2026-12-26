module

public import CrossZero.UpperEntrance

@[expose] public section

/-! Compose the true upper leg with the horizontal theorem.
The positivity test is equivalent to a first hit. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.UpperArc
open Horizontal
variable {n N : ℕ} {K : Set BasePoint} {v c a k T M : ℝ}
  {b : Chart K (n+1)} {w : Weight b (N+1)} {x : Family}

structure Side (w : Weight b (N+1)) (c v a k T : ℝ) where
  L : Family → ℝ
  ε : ℝ
  entrance : Entrance b c v a k T L
  level : v ∈ Ioc 0 ε
  exit : Exit b c (atLimit a k)
  norm : 0 < w.normValue c (atLimit a k)
  valid : ∀ᶠ p in 𝓝 (atLimit a k), 0 < p.m → w.Valid c p ε

theorem sides {b : Chart (outer M) (n+1)} (w : Weight b (N+1))
    (hM : 1 ≤ M) (hp : ‖atLimit a k‖ < M) (h : Regular k T) :
    ∀ᶠ c in 𝓝[>] (0:ℝ), ∀ᶠ v in 𝓝[>] (0:ℝ), Nonempty (Side w c v a k T) := by
  filter_upwards [w.valid (Nat.succ_pos _) hM hp,entrances b hM hp h] with c hw he
  obtain ⟨e,hn,ε,hε,hv⟩ := hw
  filter_upwards [he,Ioo_mem_nhdsGT hε] with v hl ht
  exact ⟨hl.choose,ε,hl.choose_spec,Ioo_subset_Ioc_self ht,e,hn,hv⟩

def left (c : ℝ) (x : Family) := (x.1.actual c).FL (Q c x)
def reaches (c : ℝ) (x : Family) := Reaches (x.1.actual c).field (turn c x) Bottom

namespace Side
variable (f : Side w c v a k T)

def entry (x : Family) : Foot := (x.1,f.L x)
def tail (x : Family) := w.tail c (fixedV v) (f.entry x)
def openAt (x : Family) := allowed b c x.1 (x.1.m*f.L x) 1

lemma entry0 : f.entry (atLimit a k,T) = (atLimit a k,foot a k T) :=
  Prod.ext rfl f.entrance.value

lemma entry_c : ContDiffAt ℝ (n+2:ℕ) f.entry (atLimit a k,T) :=
  contDiffAt_fst.prodMk f.entrance.smooth

lemma tail_c : ContDiffAt ℝ (n+2:ℕ) f.tail (atLimit a k,T) := by
  have hi := w.tail_c (Nat.succ_pos _) f.exit f.norm (f.entrance.reg.foot_pos a).le
    (V := fixedV v) contDiffAt_const
  rw [← f.entry0] at hi
  exact hi.comp _ (f := f.entry) f.entry_c

lemma small : ∃ R : Family → ℝ, ContDiffAt ℝ (n+1:ℕ) R (atLimit a k,T) ∧
    ∀ x : Family, f.tail x = x.1.m^(N+1) * R x := by
  have hi := w.remainder_c (Nat.succ_pos _) (Nat.succ_pos _) f.exit f.norm
    (f.entrance.reg.foot_pos a).le (V := fixedV v) contDiffAt_const
  rw [← f.entry0] at hi
  refine ⟨fun x => f.L x^(N+1)*w.remainder c (fixedV v) (f.entry x),
    ((f.entrance.smooth.of_le (by simp)).pow _).mul
      (hi.comp _ (f := f.entry) (f.entry_c.of_le (by exact_mod_cast (show n+1 ≤ n+2 by omega)))),fun x => ?_⟩
  rw [tail,w.split,entry,mul_pow,mul_assoc];rfl

structure Good (x : Family) : Prop where
  valid : w.Valid c x.1 f.ε
  range : x.1.m*f.L x ∈ Ioo 0 1
  upper : Above (x.1.actual c).field (turn c x) (point b c v f.L x)
  regular : w.Regular c (fixedV v) (f.entry x)
  denominator : 0 < w.denominator c (fixedV v) (f.entry x)
  sign : 0 < f.L x
  slope : Saddle.lastD f.L x < 0
  entry_c : ContDiffAt ℝ (n+2:ℕ) f.L x
  tail_c : ContDiffAt ℝ (n+2:ℕ) (w.tail c (fixedV v)) (f.entry x)

lemma good : ∀ᶠ x in 𝓝 (atLimit a k,T), 0 < x.1.m → f.Good x := by
  have he := f.entry_c.continuousAt.tendsto
  rw [f.entry0] at he
  have hr := w.denominator_near (Nat.succ_pos _) f.exit f.norm (f.entrance.reg.foot_pos a).le
    (V := fixedV v) f.level.1 contDiffAt_const
  have hi := w.tail_c (Nat.succ_pos _) f.exit f.norm (f.entrance.reg.foot_pos a).le
    (V := fixedV v) contDiffAt_const
  filter_upwards [continuousAt_fst.eventually f.valid,f.entrance.nearby,he.eventually hr,
    he.eventually (hi.eventually (by simp))] with x hx ht hs hc hm
  exact ⟨hx hm,(ht.2.2.2 hm).1,(ht.2.2.2 hm).2,hs.1,hs.2.1,ht.1,ht.2.1,ht.2.2.1,hc⟩

namespace Good
variable {f : Side w c v a k T} (h : f.Good x)
include h

lemma domain : reaches c x ↔ f.openAt x :=
  h.upper.reaches.trans (h.valid.ready.first h.range f.level)

lemma positive : reaches c x ↔ 0 < f.tail x :=
  h.upper.reaches.trans (h.valid.real_hit (V := fixedV v) h.range f.level)

lemma zero (hr : ¬ reaches c x) : f.tail x = 0 :=
  h.valid.vanishes h.range (mt h.domain.mpr hr) (fixedV v)

lemma value (hr : reaches c x) :
    left c x = b.floor c x.1 + f.tail x := by
  have he := h.upper.hit (h.upper.reaches.mp hr)
  rw [left,Params.FL,Params.arrival,Params.shot,one_smul]
  change q (hit (x.1.actual c).field (turn c x) Bottom).2 = _
  rw [he]
  exact (h.valid.physical (V := fixedV v) h.range f.level (h.domain.mp hr)).1

end Good
end Side
end CrossZero.UpperArc
