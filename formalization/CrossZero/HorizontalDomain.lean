module

public import CrossZero.ExitFactor

@[expose] public section

/-! Unconditional entrance-to-bottom theorem. All neighbourhoods
and all strip conditions are obtained from the constructed chart. -/
noncomputable section
open Set Filter Topology Metric
namespace CrossZero.Horizontal
open Fiber

variable {M a k c l v ε : ℝ} {p : Settings} {n : ℕ} {K : Set BasePoint} {b : Chart K n}

structure Ready (b : Chart K n) (c : ℝ) (p : Settings) (ε : ℝ) : Prop extends
    Strip b c p 1 ε where
  terminal : ∀ w ∈ Ioc (0:ℝ) ε, 0 < b.tailFactor c (p,w) ∧
    ContDiffAt ℝ n (b.tailFactor c) (p,w) ∧ Clear (p.actual c).field (b.outlet c (p,w))

def outer (M : ℝ) := closedBall (0:BasePoint) (M+1)

lemma inner (M : ℝ) : closedBall (0:BasePoint) M ⊆ interior (outer M) :=
  (closedBall_subset_ball (by linarith : M < M+1)).trans
    (interior_maximal ball_subset_closedBall isOpen_ball)

lemma ray_inner (hM : 1 ≤ M) (hp : ‖p‖ ≤ M) (hm : 0 < p.m) {u : ℝ}
    (hu : u ∈ Icc (0:ℝ) 1) : ray p u ∈ closedBall (0:BasePoint) M := by
  have h := ray_bounds hm hu.1
  rw [mem_closedBall_zero_iff,Prod.norm_def,Prod.norm_def]
  exact max_le hp (max_le ((Real.norm_of_nonneg hu.1).trans_le (hu.2.trans hM))
    ((Real.norm_of_nonneg h.1).trans_le (h.2.trans hM)))

lemma exit_inner (hM : 1 ≤ M) (hp : ‖atLimit a k‖ ≤ M) :
    ray (atLimit a k) 1 ∈ interior (outer M) := by
  apply inner
  rw [mem_closedBall_zero_iff,Prod.norm_def,Prod.norm_def]
  exact max_le hp (max_le (by simpa [ray] using hM) (by simp [ray];linarith))

theorem ready (b : Chart (outer M) n) (hn : 0 < n) (hM : 1 ≤ M) (hp : ‖atLimit a k‖ < M) :
    ∀ᶠ c in 𝓝[>] (0:ℝ), Exit b c (atLimit a k) ∧
      ∃ ε > 0, ∀ᶠ p in 𝓝 (atLimit a k), 0 < p.m → Ready b c p ε := by
  obtain ⟨r,hr,h⟩ := strips b (isCompact_closedBall _ M) (inner M)
  filter_upwards [exits b (exit_inner hM hp.le),Ioo_mem_nhdsGT hr] with c he hc
  obtain ⟨d,hd,ht⟩ := Metric.eventually_nhds_iff.mp (he.tail_near hn)
  let ε := min r (d/2)
  have hε : 0 < ε := lt_min hr (half_pos hd)
  have hε' : ε ≤ r := min_le_left _ _
  refine ⟨he,ε,hε,?_⟩
  filter_upwards [ball_mem_nhds (atLimit a k) hd,continuousAt_id.norm.eventually
    (gt_mem_nhds hp)] with p h1 h2 hm
  have hs := h c hc p 1 hm (fun _ hu => ray_inner hM h2.le hm hu)
  refine ⟨⟨hs.scale,hs.ratio,hε,fun u hu w hw => hs.domain _ hu _
    ⟨(neg_le_neg hε').trans hw.1,hw.2.trans hε'⟩,hs.decay⟩,fun w hw => ?_⟩
  apply ht (y := (p,w))
  rw [Prod.dist_eq,max_lt_iff,dist_zero_right,Real.norm_of_nonneg hw.1.le]
  exact ⟨h1,hw.2.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hd))⟩

namespace Ready
variable (h : Ready b c p ε)
include h

lemma first (hl : l ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioc (0:ℝ) ε) :
    Reaches (p.actual c).field (b.read c p l v) Bottom ↔ allowed b c p l 1 :=
  h.toStrip.hit_iff hl.1 hl.2 hv fun w hw => (h.terminal w hw).2.2

lemma formula (hl : l ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioc (0:ℝ) ε)
    (ha : allowed b c p l 1) :
    landing b c p l v = b.floor c p +
      b.amplitude c p l v 1 * b.tailFactor c (p,b.amplitude c p l v 1) ∧
    b.floor c p < landing b c p l v := by
  have hh := (h.toStrip.hit hl.1 hl.2 hv (fun w hw => (h.terminal w hw).2.2) ha).2
  have hb := b.amplitude_bounds hv.1 hl.2.le ha
    (fun u hu => lt_trans (by norm_num) (h.decay u ⟨hl.1.le.trans hu.1,hu.2⟩))
  have ht := (h.terminal _ ⟨hb.1,hb.2.trans hv.2⟩).1
  rw [hh,← b.finish_eq c (p,b.amplitude c p l v 1),b.finish_split]
  exact ⟨rfl,lt_add_of_pos_right _ (mul_pos hb.1 ht)⟩

end Ready

theorem domain (a k : ℝ) (n : ℕ) :
    ∃ M : ℝ, ∃ b : Chart (outer M) (n+1), ∀ᶠ c in 𝓝[>] (0:ℝ),
      Exit b c (atLimit a k) ∧ ∃ ε > 0, ∀ᶠ p in 𝓝 (atLimit a k), 0 < p.m →
        ∀ l ∈ Ioo (0:ℝ) 1, ∀ v ∈ Ioc (0:ℝ) ε,
        (Reaches (p.actual c).field (b.read c p l v) Bottom ↔ allowed b c p l 1) ∧
        (allowed b c p l 1 → landing b c p l v = b.floor c p +
          b.amplitude c p l v 1 * b.tailFactor c (p,b.amplitude c p l v 1) ∧
          b.floor c p < landing b c p l v) := by
  let M := ‖atLimit a k‖+1
  obtain ⟨b⟩ := chart (show IsCompact (outer M) from isCompact_closedBall _ _) (n+1)
  refine ⟨M,b,?_⟩
  filter_upwards [ready b (Nat.succ_pos _) (by unfold M;linarith [norm_nonneg (atLimit a k)])
    (a := a) (k := k) (by unfold M;linarith)] with c hc
  obtain ⟨e,ε,hε,hs⟩ := hc
  refine ⟨e,ε,hε,?_⟩
  filter_upwards [hs] with p hp hm l hl v hv
  exact ⟨(hp hm).first hl hv,(hp hm).formula hl hv⟩

end CrossZero.Horizontal
