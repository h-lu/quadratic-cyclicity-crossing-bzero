module

public import CrossZero.PeakDomain

@[expose] public section

/-! Differentiate the real shot in unscaled Q, before taking logs. -/
noncomputable section
open Set Filter Topology Real
open scoped ContDiff
namespace CrossZero.UpperArc.Peak
open Horizontal Saddle
variable {a c v : ℝ} {K : Set BasePoint} {n J N : ℕ}
  {b : Chart K (n+1)} {w : Weight b (N+1)} {x : Family}

namespace Shot
variable (f : Shot w c v a J)

def logSpeed (x : Family) := log (f.speed x)
def slopeAction (d : ℝ) (x : Family) := w.J c d (fixedV v) (f.entry x)
def P (d : ℝ) (x : Family) := w.reciprocal c d (fixedV v) (f.entry x)

namespace Live
variable {f : Shot w c v a J} (h : f.Live x)
include h

lemma motion : HasDerivAt (fun t => f.L (x.1,t)) (f.L x*f.speed x*(J:ℝ)/x.2) x.2 :=
  f.motion h.good.time h.good.entry_c h.good.sign

lemma left_deriv : HasDerivAt (fun t => (x.1.actual c).FL (f.top (x.1,t)))
    (lastD (w.tail c (fixedV v)) (f.entry x) * (f.L x*f.speed x*(J:ℝ)/x.2)) x.2 := by
  have hd := (lastD_eq (g := w.tail c (fixedV v)) (x := (x.1,f.L x)) h.good.tail_c).comp_of_eq
    x.2 h.motion rfl
  refine (hd.const_add (b.floor c x.1)).congr_of_eventuallyEq ?_
  exact (show ContinuousAt (fun t => (x.1,t)) x.2 by fun_prop).eventually
    (h.near.mono fun _ hy => hy.value)

lemma tail_slope : 0 < lastD (w.tail c (fixedV v)) (f.entry x) :=
  (h.good.valid.oriented zero_lt_one h.good.range h.good.regular h.good.denominator h.openAt).1

lemma dot_pos : 0 < dot (w.tail c (fixedV v)) (f.entry x) :=
  mul_pos h.good.sign h.tail_slope

lemma dFL : HasDerivAt (x.1.actual c).FL
    (-(dot (w.tail c (fixedV v)) (f.entry x)*f.speed x*factor (J := J) (c := c) x)) (f.top x) := by
  apply (f.back h.good.valid.ready.ratio h.good.time h.left_deriv).congr_deriv
  have ht := h.good.time
  have hj : 0 < (J:ℝ) := by exact_mod_cast f.power
  rw [dot,show (f.entry x).2 = f.L x from rfl]
  field_simp

lemma factor_pos : 0 < factor (J := J) (c := c) x :=
  f.factor_pos h.good.valid.ready.ratio h.good.time

lemma slope_neg : deriv (x.1.actual c).FL (f.top x) < 0 := by
  rw [h.dFL.deriv]
  exact neg_neg_of_pos (mul_pos (mul_pos h.dot_pos h.good.speed_pos) h.factor_pos)

lemma log_identity (d : ℝ) :
    d*Real.log (-deriv (x.1.actual c).FL (f.top x)) =
      -f.slopeAction d x + d*f.logSpeed x + d*Real.log (factor (J := J) (c := c) x) := by
  rw [h.dFL.deriv,neg_neg,Real.log_mul (mul_pos h.dot_pos h.good.speed_pos).ne' h.factor_pos.ne',
    Real.log_mul h.dot_pos.ne' h.good.speed_pos.ne']
  unfold slopeAction Weight.J logSpeed
  ring

lemma log_formula : f.logSpeed x = (J:ℝ)*f.u.expo x.1*log x.2+log (f.U x) := by
  rw [logSpeed,speed,Real.log_mul (f.weight_pos h.good.time).ne' h.good.unit.ne',
    Frame.weight,max_eq_left h.good.time.le,Real.log_rpow h.good.time]

lemma P_pos {d : ℝ} (hd : 0 < d) : 0 < f.P d x :=
  (h.good.valid.oriented hd h.good.range h.good.regular h.good.denominator h.openAt).2.2

end Live
end Shot
end CrossZero.UpperArc.Peak
