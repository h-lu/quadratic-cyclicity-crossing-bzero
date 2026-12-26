module

public import CrossZero.StopDivergence

@[expose] public section

/-! Lower comparisons for the actual logarithms, including when
both the entry speed and the amplitude tend to zero. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Horizontal
variable {n N : ℕ} {K : Set BasePoint} {c v r y ε : ℝ} {p : Settings} {b : Chart K n}

def Chart.total (b : Chart K n) (c : ℝ) (x : Zoom) :=
  (c*x.1)^2*b.cost c (zoom x).1 (largeEntry x) 1

def Chart.exitSpeed (b : Chart K n) (c : ℝ) (p : Settings) := b.pi (c,ray p 1)

namespace Weight
variable (w : Weight b N)

def adjustV (c v : ℝ) (x : Zoom) :=
  -(c*x.1)^2*Real.log (w.valueFactor c (fixedV v) (zoom x))

def adjustJ (c v : ℝ) (x : Zoom) :=
  (c*x.1)^2*(Real.log (b.exitSpeed c (zoom x).1) -
    Real.log (w.slopeFactor c (fixedV v) (zoom x)))

structure Physical (c v ε : ℝ) (x : Zoom) : Prop where
  path : b.OpenPath c x
  interval : largeEntry x < 1
  valid : w.Valid c (zoom x).1 ε
  regular : w.Regular c (fixedV v) (zoom x)
  positive : 0 < w.valueFactor c (fixedV v) (zoom x)

namespace Physical
variable {w : Weight b N} {x : Zoom} (h : w.Physical c v ε x)
include h

lemma entry : (zoom x).1.m*x.2.2 ∈ Ioo (0:ℝ) 1 := by
  rw [← largeEntry_eq]
  exact ⟨mul_pos h.path.1 (mul_pos h.path.2.1 h.path.2.2.1),h.interval⟩

lemma allowed' : allowed b c (zoom x).1 ((zoom x).1.m*x.2.2) 1 := by
  rw [← largeEntry_eq];exact h.path.2.2.2

lemma actual (hv : v ∈ Ioc (0:ℝ) ε) :
    Reaches (x.2.1.actual (c*x.1)).field (initialPoint b c v x) Bottom ∧
    q (bottomHit ((x.2.1.actual (c*x.1)).field,initialPoint b c v x)).2 =
      b.floor c (zoom x).1+w.tail c (fixedV v) (zoom x) := by
  rw [← Settings.stretch_real]
  exact ⟨(h.valid.ready.first h.entry hv).mpr h.allowed',
    (h.valid.physical (V := fixedV v) h.entry hv h.allowed').1⟩

lemma value : w.costValue c v x = b.total c x + w.adjustV c v x := by
  rcases x with ⟨r,q,t⟩
  have hh := h.valid.value_log h.entry h.allowed' h.positive ((c*r)^2)
  rw [costValue,Chart.total,largeEntry_eq,adjustV,neg_mul,← sub_eq_add_neg]
  exact hh

lemma slope (hs : b.Slow c) :
    b.total c x/2 + w.adjustJ c v x ≤ w.costSlope c v x := by
  have hl := h.valid.ready.toStrip.log_loss ⟨h.entry.1,h.entry.2.le⟩ h.allowed'
    (fun t ht => h.valid.box t (Icc_subset_Icc_left h.entry.1.le ht)) hs
  have he : b.speedIn c (zoom x) = b.pi (c,ray (zoom x).1 ((zoom x).1.m*x.2.2)) := by
    rcases x with ⟨r,q,t⟩
    exact congrArg (fun y => b.pi (c,y)) (foot_eq h.valid.ready.ratio t)
  have hh := h.valid.slope_log h.entry h.allowed' h.regular ((c*x.1)^2)
  change w.costSlope c v x = (c*x.1)^2*b.cost c (zoom x).1 ((zoom x).1.m*x.2.2) 1-
    (c*x.1)^2*Real.log (w.slopeFactor c (fixedV v) (zoom x))+
    (c*x.1)^2*Real.log (b.speedIn c (zoom x)) at hh
  rw [hh,he,Chart.total,largeEntry_eq,adjustJ,Chart.exitSpeed]
  linarith [mul_le_mul_of_nonneg_left hl (sq_nonneg (c*x.1))]

end Physical
end Weight
end CrossZero.Horizontal
