module

public import CrossZero.UpperPair

@[expose] public section

/-! Exact comparison of both derivatives and both arrivals.
The factor (cm)² cancels before taking logarithms. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc
open Horizontal Saddle
variable {n N : ℕ} {K K' : Set BasePoint} {v c a k T d : ℝ}
  {b : Chart K (n+1)} {b' : Chart K' (n+1)} {w : Weight b (N+1)} {u : Weight b' (N+1)}
  {x : Family}

namespace Side
variable (f : Side w c v a k T)

def rate (x : Family) := -lastD f.L x/f.L x
def logRate (x : Family) := Real.log (f.rate x)
def slopeAction (d : ℝ) (x : Family) := w.J c d (fixedV v) (f.entry x)

lemma rate0 : f.rate (atLimit a k,T) = cubic a k (foot a k T)/UpperArc.base k T := by
  rw [rate,f.entrance.slope,f.entrance.value]
  have hp := f.entrance.reg.foot_pos a
  field_simp

lemma rate_pos : 0 < f.rate (atLimit a k,T) :=
  div_pos (neg_pos.mpr f.entrance.slope_neg)
    (f.entrance.value.symm ▸ f.entrance.reg.foot_pos a)

lemma rate_c : ContDiffAt ℝ (n+1:ℕ) f.rate (atLimit a k,T) :=
  (lastD_smooth f.entrance.smooth).neg.div
    (f.entrance.smooth.of_le (by simp)) (by rw [f.entrance.value];exact (f.entrance.reg.foot_pos a).ne')

lemma logRate_c : ContDiffAt ℝ (n+1:ℕ) f.logRate (atLimit a k,T) :=
  f.rate_c.log f.rate_pos.ne'

lemma Live.rate_positive {f : Side w c v a k T} (h : f.Live x) : 0 < f.rate x :=
  div_pos (neg_pos.mpr h.good.slope) h.good.sign

lemma Live.log_identity {f : Side w c v a k T} (h : f.Live x) (d : ℝ) :
    d*Real.log (-deriv (x.1.actual c).FL (Q c x)) =
      -f.slopeAction d x + d*f.logRate x + d*Real.log ((c*x.1.m)^2) := by
  rw [h.dFL_factor]
  change d*Real.log (dot (w.tail c (fixedV v)) (f.entry x)*f.rate x*(c*x.1.m)^2) = _
  rw [Real.log_mul (mul_pos h.dot_pos h.rate_positive).ne'
    (pow_ne_zero _ (mul_pos f.exit.scale h.good.valid.ready.ratio).ne'),
    Real.log_mul h.dot_pos.ne' h.rate_positive.ne']
  unfold slopeAction Weight.J logRate rate
  ring

end Side

namespace Both
variable {f : Side w c v a k T} {g : Side u c v (-a) k T} (h : Both f g x)
include h

lemma near : ∀ᶠ y in 𝓝 x, Both f g y :=
  h.1.near.and ((swap_c (r := 1)).continuous.continuousAt.eventually h.2.near)

lemma passes' : (x.1.actual c).passes (Q c x) := (passes c x).mpr ⟨h.1.1,h.2.1⟩

lemma value : (x.1.actual c).f (Q c x) =
    (b.floor c x.1-b'.floor c x.1.flip) + (f.tail x-g.tail (swap x)) := by
  rw [Params.f,right]
  change left c x - left c (swap x) = _
  rw [h.1.value,h.2.value]
  unfold swap
  ring

lemma derivative (d : ℝ) : (x.1.actual c).D d (Q c x) =
    g.slopeAction d (swap x)-f.slopeAction d x+d*(f.logRate x-g.logRate (swap x)) := by
  have hl := h.1.log_identity d
  have hr := h.2.log_identity d
  have hs : deriv ((swap x).1.actual c).FL (Q c x) < 0 := h.2.slope_neg
  rw [Params.D,right_eq c x,← neg_div_neg_eq,
    Real.log_div (neg_pos.mpr h.1.slope_neg).ne' (neg_pos.mpr hs).ne',mul_sub,hl]
  change _ - d*Real.log (-deriv ((swap x).1.actual c).FL (Q c (swap x))) = _
  rw [hr]
  simp only [swap,Settings.flip_m]
  ring

end Both
end CrossZero.UpperArc
