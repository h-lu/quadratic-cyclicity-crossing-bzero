module

public import CrossZero.EntryFactor

@[expose] public section

/-! The tail, with its prescribed power factored out, is jointly
smooth in all the scaled parameters and in the foot coordinate y.
Its positive set coincides with the genuine domain. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Horizontal
open Saddle

variable {n N : ℕ} {K : Set BasePoint} {b : Chart K n} {c y a k ε : ℝ} {p : Settings}
  {V : Foot → ℝ}

namespace Weight
variable (w : Weight b N)

def through (c : ℝ) (V : Foot → ℝ) (x : Foot) := V x*w.factor c x

def target (c : ℝ) (V : Foot → ℝ) (x : Foot) := (x.1,w.through c V x)

def tail (c : ℝ) (V : Foot → ℝ) (x : Foot) :=
  b.finish c (w.target c V x) - b.floor c x.1

def remainder (c : ℝ) (V : Foot → ℝ) (x : Foot) :=
  V x*w.coefficient c x*b.tailFactor c (w.target c V x)

lemma tail_identity (c : ℝ) (V : Foot → ℝ) (x : Foot) :
    w.tail c V x = w.through c V x*b.tailFactor c (w.target c V x) := by
  rw [tail,target,b.finish_split,add_sub_cancel_left]

lemma split (c : ℝ) (V : Foot → ℝ) (x : Foot) :
    w.tail c V x = (x.1.m*x.2)^N*w.remainder c V x := by
  rw [w.tail_identity,through,factor,remainder]
  ring

lemma target_base (hN : 0 < N) (e : Exit b c p) (V : Foot → ℝ) (y : ℝ) :
    w.target c V (p,y) = (p,0) := by
  simp [target,through,w.factor_zero hN e.center]

lemma target_c (h : 0 < w.normValue c p) (hp : p.m+1 ≠ 0) (hy : 0 ≤ y)
    (hv : ContDiffAt ℝ (n+1:ℕ) V (p,y)) :
    ContDiffAt ℝ (n+1:ℕ) (w.target c V) (p,y) :=
  contDiffAt_fst.prodMk (hv.mul ((w.factor_c h hp hy).of_le (by exact_mod_cast
    (show n+1 ≤ n+2 by omega))))

lemma tail_c (hN : 0 < N) (e : Exit b c p) (h : 0 < w.normValue c p) (hy : 0 ≤ y)
    (hv : ContDiffAt ℝ (n+1:ℕ) V (p,y)) :
    ContDiffAt ℝ (n+1:ℕ) (w.tail c V) (p,y) := by
  have hf : ContDiffAt ℝ (n+1:ℕ) (b.finish c) (w.target c V (p,y)) := by
    rw [w.target_base hN e];exact e.finish_c
  exact (hf.comp (p,y) (f := w.target c V)
    (w.target_c h (by rw [e.plus];norm_num) hy hv)).sub
      (e.floor_c.comp (p,y) (f := Prod.fst) contDiffAt_fst)

lemma remainder_c (hn : 0 < n) (hN : 0 < N) (e : Exit b c p) (h : 0 < w.normValue c p)
    (hy : 0 ≤ y) (hv : ContDiffAt ℝ (n+1:ℕ) V (p,y)) :
    ContDiffAt ℝ n (w.remainder c V) (p,y) := by
  have hf : ContDiffAt ℝ n (b.tailFactor c) (w.target c V (p,y)) := by
    rw [w.target_base hN e];exact (e.tail_near hn).self_of_nhds.2.1
  have hp : p.m+1 ≠ 0 := by rw [e.plus];norm_num
  have hh := (w.coefficient_c h hp hy).of_le (show ((n+1:ℕ):ℕ∞ω) ≤ ↑(n+2:ℕ) by
    exact_mod_cast (show n+1 ≤ n+2 by omega))
  exact ((hv.mul hh).of_le (by simp)).mul (hf.comp (p,y) (f := w.target c V)
    ((w.target_c h hp hy hv).of_le (by simp)))

namespace Valid
variable {w : Weight b N} (h : w.Valid c p ε)
include h

lemma physical (hy : p.m*y ∈ Ioo (0:ℝ) 1) (hv : V (p,y) ∈ Ioc (0:ℝ) ε)
    (ha : allowed b c p (p.m*y) 1) :
    landing b c p (p.m*y) (V (p,y)) = b.floor c p + w.tail c V (p,y) ∧
      0 < w.tail c V (p,y) := by
  obtain ⟨hf,ht⟩ := h.ready.formula hy hv ha
  rw [w.tail_identity,target,through,h.open_factor ⟨hy.1,hy.2.le⟩ ha]
  rw [hf] at ht
  exact ⟨hf,(lt_add_iff_pos_right _).mp ht⟩

lemma vanishes (hy : p.m*y ∈ Ioo (0:ℝ) 1) (ha : ¬ allowed b c p (p.m*y) 1)
    (V : Foot → ℝ) : w.tail c V (p,y) = 0 := by
  rw [w.tail_identity,through,h.closed_factor ⟨hy.1,hy.2.le⟩ ha,mul_zero,zero_mul]

lemma real_hit (hy : p.m*y ∈ Ioo (0:ℝ) 1) (hv : V (p,y) ∈ Ioc (0:ℝ) ε) :
    Reaches (p.actual c).field (b.read c p (p.m*y) (V (p,y))) Bottom ↔
      0 < w.tail c V (p,y) := by
  rw [h.ready.first hy hv]
  refine ⟨fun ha => (h.physical hy hv ha).2,fun ht => ?_⟩
  by_contra ha
  exact ht.ne' (h.vanishes hy ha V)

end Valid
end Weight

theorem smooth_tail (a k : ℝ) (n N : ℕ) :
    ∃ M : ℝ, ∃ b : Chart (outer M) (n+1), ∃ w : Weight b (N+1),
      ∀ᶠ c in 𝓝[>] (0:ℝ), Exit b c (atLimit a k) ∧ 0 < w.normValue c (atLimit a k) ∧
        ∃ ε > 0, ∀ᶠ p in 𝓝 (atLimit a k), 0 < p.m → w.Valid c p ε := by
  let M := ‖atLimit a k‖+1
  have hk : IsCompact (outer M) := isCompact_closedBall _ _
  obtain ⟨b⟩ := chart hk (n+1)
  obtain ⟨w⟩ := weight b hk (N+1)
  exact ⟨M,b,w,w.valid (Nat.succ_pos _) (by unfold M;linarith [norm_nonneg (atLimit a k)])
    (by unfold M;linarith)⟩

end CrossZero.Horizontal
