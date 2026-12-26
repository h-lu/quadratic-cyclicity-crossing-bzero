module

public import CrossZero.PeakGap

@[expose] public section

/-! Differentiate the comparison on each open turn. The non-power
part of the logarithmic derivative remains smooth at t=0. -/
noncomputable section
open Set Filter Topology Real
open scoped ContDiff
namespace CrossZero.UpperArc.Peak
open Horizontal Saddle
variable {a c v : ℝ} {K : Set BasePoint} {n J N : ℕ}
  {b : Chart K (n+1)} {w : Weight b (N+1)} {x : Family}

namespace Shot
variable (f : Shot w c v a J)

def logUnit (x : Family) := log (f.U x)
def increment (x : Family) := x.2/(J:ℝ)*lastD f.logUnit x
def change (x : Family) := f.u.expo x.1 + f.increment x
def action (d : ℝ) (x : Family) := f.slopeAction d x - d*f.logSpeed x
def gradient (d : ℝ) (x : Family) := f.speed x/f.P d x+d*f.change x

lemma logUnit_c : ContDiffAt ℝ 7 f.logUnit (ref a,0) := f.U_c.log f.Up.ne'
lemma increment_c : ContDiffAt ℝ 6 f.increment (ref a,0) :=
  (contDiffAt_snd.div_const _).mul (lastD_smooth (n := 6) f.logUnit_c)
lemma change_c : ContDiffAt ℝ 6 f.change (ref a,0) :=
  by
    have hh : ContDiffAt ℝ 6 (fun x : Family => f.u.expo x.1) (ref a,0) :=
      (f.u.expo_c.of_le (by norm_num : (6:ℕ∞ω) ≤ 15)).comp (ref a,0)
        (f := @Prod.fst Settings ℝ) contDiffAt_fst
    exact hh.add f.increment_c

@[simp] lemma change_zero (p : Settings) : f.change (p,0) = f.u.expo p := by simp [change,increment]

namespace Live
variable {f : Shot w c v a J} {d : ℝ} (h : f.Live x)
include h

lemma slope_partial (hd : 0 < d) :
    HasDerivAt (fun t => f.slopeAction d (x.1,t)) (-(J:ℝ)/x.2*(f.speed x/f.P d x)) x.2 := by
  have hj : dot (w.J c d (fixedV v)) (f.entry x) < 0 :=
    (h.good.valid.oriented hd h.good.range h.good.regular h.good.denominator h.openAt).2.1
  have he : f.P d x = -1/dot (w.J c d (fixedV v)) (f.entry x) :=
    h.good.valid.reciprocal_eq d h.good.range h.good.regular h.openAt
  have hn : lastD (w.J c d (fixedV v)) (f.entry x) ≠ 0 :=
    (neg_of_mul_neg_right hj h.good.sign.le).ne
  have ht : HasDerivAt (fun t => w.J c d (fixedV v) (x.1,t))
      (lastD (w.J c d (fixedV v)) (f.entry x)) (f.L x) :=
    (differentiableAt_of_deriv_ne_zero hn).hasDerivAt
  refine (ht.comp x.2 h.motion).congr_deriv ?_
  rw [he,dot,show (f.entry x).2 = f.L x from rfl]
  simp only [div_eq_mul_inv,mul_inv,inv_neg,inv_one,inv_inv]
  ring

lemma speed_partial : HasDerivAt (fun t => f.logSpeed (x.1,t)) ((J:ℝ)/x.2*f.change x) x.2 := by
  have hj : 0 < (J:ℝ) := by exact_mod_cast f.power
  have ht := h.good.time
  have hd := ((Real.hasDerivAt_log ht.ne').const_mul ((J:ℝ)*f.u.expo x.1)).add
    (lastD_eq (n := 6) (g := f.logUnit) (h.good.speed_c.log h.good.unit.ne'))
  refine (hd.congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [Shot.change,increment]
    field_simp
  exact (show ContinuousAt (fun t => (x.1,t)) x.2 by fun_prop).eventually
    (h.near.mono fun _ hy => hy.log_formula)

lemma action_partial (hd : 0 < d) :
    HasDerivAt (fun t => f.action d (x.1,t)) (-(J:ℝ)/x.2*f.gradient d x) x.2 := by
  apply ((h.slope_partial hd).sub (h.speed_partial.const_mul d)).congr_deriv
  rw [gradient]
  ring

end Live
end Shot

namespace Both
variable {f : Shot w c v a J} {g : Shot w c v (-a) J}
variable {d : ℝ} (h : Both f g x)
include h

lemma action (d : ℝ) : (x.1.actual c).D d (f.top x) =
    g.action d (swap x) - f.action d x := by
  rw [h.derivative,Shot.action,Shot.action]
  ring

lemma gradient (hd : 0 < d) :
    HasDerivAt ((x.1.actual c).D d)
      ((g.gradient d (swap x)-f.gradient d x)*Shot.factor (J := J) (c := c) x) (f.top x) := by
  have he : HasDerivAt (fun t => (x.1.actual c).D d (f.top (x.1,t)))
      (-(J:ℝ)/x.2*(g.gradient d (swap x)-f.gradient d x)) x.2 := by
    rw [mul_sub]
    refine ((h.right.action_partial hd).sub (h.left.action_partial hd)).congr_of_eventuallyEq ?_
    exact (show ContinuousAt (fun t => (x.1,t)) x.2 by fun_prop).eventually
      (h.near.mono fun _ hy => hy.action d)
  apply (f.back h.left.good.valid.ready.ratio h.left.good.time he).congr_deriv
  have hj : 0 < (J:ℝ) := by exact_mod_cast f.power
  have ht := h.left.good.time
  field_simp

end Both
end CrossZero.UpperArc.Peak
