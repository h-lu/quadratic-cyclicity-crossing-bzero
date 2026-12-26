module

public import CrossZero.UpperGate

@[expose] public section

/-! The actual domain and displacement in terms of the two
coordinates at a fixed normal level. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc
open Horizontal Saddle
variable {a k c v Q ε l r t d : ℝ} {K : Set BasePoint} {n N : ℕ}
    {b : Chart K (n+1)} {w : Weight b (N+1)} {p : Settings}

lemma pass_iff : (p.actual c).passes Q ↔ HitAt p c Q ∧ HitAt p.flip c Q := by
  rw [Params.passes,flip_passes,← Settings.flip_actual]
  rfl

structure Gates (w : Weight b (N+1)) (c v : ℝ) (p : Settings) (Q l r : ℝ) : Prop where
  left : Gate w c v p Q l
  right : Gate w c v p.flip Q r

def passDelta (w : Weight b (N+1)) (c v : ℝ) (p : Settings) (l r : ℝ) :=
  (b.floor c p-b.floor c p.flip) + (w.tail c (fixedV v) (p,l) - w.tail c (fixedV v) (p.flip,r))

namespace Gates
variable (h : Gates w c v p Q l r)
include h

lemma open_iff (hq : (p.actual c).regular Q) :
    (p.actual c).passes Q ↔ (p.actual c).openTurn Q := by
  refine ⟨fun hh => ?_,fun hh => hh.passes⟩
  obtain ⟨hl,hr⟩ := pass_iff.mp hh
  refine ⟨hq,h.left.transverse hl hq.1,trans_rev ?_⟩
  rw [← Settings.flip_actual]
  exact h.right.transverse hr hq.1

lemma domain : (p.actual c).passes Q ↔
    allowed b c p (p.m*l) 1 ∧ allowed b c p.flip (p.flip.m*r) 1 :=
  pass_iff.trans (and_congr h.left.domain h.right.domain)

lemma positive : (p.actual c).passes Q ↔
    0 < w.tail c (fixedV v) (p,l) ∧ 0 < w.tail c (fixedV v) (p.flip,r) :=
  pass_iff.trans (and_congr h.left.positive h.right.positive)

lemma value (hv : (p.actual c).passes Q) :
    (p.actual c).f Q = passDelta w c v p l r := by
  obtain ⟨hl,hr⟩ := pass_iff.mp hv
  rw [Params.f,FR_eq,← Settings.flip_actual,h.left.value hl,h.right.value hr,passDelta]
  ring

lemma interior {t y z : ℝ} (g : Gates w c v p t y z) (hy : l ≤ y) (hz : r ≤ z)
    (hv : (p.actual c).passes Q) : (p.actual c).passes t := by
  obtain ⟨hl,hr⟩ := h.domain.mp hv
  exact g.domain.mpr ⟨fun _ hh => hl _ ⟨(mul_le_mul_of_nonneg_left hy h.left.ratio.le).trans hh.1,hh.2⟩,
    fun _ hh => hr _ ⟨(mul_le_mul_of_nonneg_left hz h.right.ratio.le).trans hh.1,hh.2⟩⟩

end Gates
end CrossZero.UpperArc
