module

public import CrossZero.UpperDifference

@[expose] public section

/-! Equation (N) in the variable T, before the denominators
are eliminated. All quantities here are genuine derivatives. -/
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

def P (d : ℝ) (x : Family) := w.reciprocal c d (fixedV v) (f.entry x)
def action (d : ℝ) (x : Family) := f.slopeAction d x - d*f.logRate x
def changeRate (x : Family) := lastD f.logRate x
def gradient (d : ℝ) (x : Family) := f.rate x/f.P d x-d*f.changeRate x

lemma changeRate_c : ContDiffAt ℝ n f.changeRate (atLimit a k,T) := lastD_smooth f.logRate_c

namespace Live
variable {f : Side w c v a k T} (h : f.Live x)
include h

lemma P_pos (hd : 0 < d) : 0 < f.P d x :=
  (h.good.valid.oriented hd h.good.range h.good.regular h.good.denominator h.openAt).2.2

lemma slope_partial (hd : 0 < d) :
    HasDerivAt (fun t => f.slopeAction d (x.1,t)) (f.rate x/f.P d x) x.2 := by
  have hj : dot (w.J c d (fixedV v)) (f.entry x) < 0 :=
    (h.good.valid.oriented hd h.good.range h.good.regular h.good.denominator h.openAt).2.1
  have he : f.P d x = -1/dot (w.J c d (fixedV v)) (f.entry x) :=
    h.good.valid.reciprocal_eq d h.good.range h.good.regular h.openAt
  have hn : lastD (w.J c d (fixedV v)) (f.entry x) ≠ 0 :=
    (neg_of_mul_neg_right hj h.good.sign.le).ne
  have ht : HasDerivAt (fun t => w.J c d (fixedV v) (x.1,t))
      (lastD (w.J c d (fixedV v)) (f.entry x)) (f.L x) :=
    (differentiableAt_of_deriv_ne_zero hn).hasDerivAt
  refine (ht.comp x.2 (lastD_eq h.good.entry_c)).congr_deriv ?_
  rw [he,rate,dot]
  change _ = -lastD f.L x/f.L x/(-1/(f.L x*_))
  have hp := h.good.sign
  field_simp

lemma action_partial (hd : 0 < d) :
    HasDerivAt (fun t => f.action d (x.1,t)) (f.gradient d x) x.2 := by
  have hc : ContDiffAt ℝ (n+1:ℕ) f.rate x :=
    (lastD_smooth h.good.entry_c).neg.div
      (h.good.entry_c.of_le (by exact_mod_cast (show n+1 ≤ n+2 by omega))) h.good.sign.ne'
  have hl : ContDiffAt ℝ (n+1:ℕ) f.logRate x := hc.log h.rate_positive.ne'
  exact (h.slope_partial hd).sub ((lastD_eq hl).const_mul d)

end Live
end Side

namespace Both
variable {f : Side w c v a k T} {g : Side u c v (-a) k T} (h : Both f g x)
include h

lemma action (d : ℝ) : (x.1.actual c).D d (Q c x) =
    g.action d (swap x) - f.action d x := by
  rw [h.derivative,Side.action,Side.action]
  ring

lemma gradient (hd : 0 < d) :
    HasDerivAt ((x.1.actual c).D d)
      ((g.gradient d (swap x)-f.gradient d x)*(c*x.1.m)^2) (Q c x) := by
  have he : HasDerivAt (fun t => (x.1.actual c).D d (Q c (x.1,t)))
      (g.gradient d (swap x)-f.gradient d x) x.2 := by
    refine ((h.2.action_partial hd).sub (h.1.action_partial hd)).congr_of_eventuallyEq ?_
    exact (show ContinuousAt (fun t => (x.1,t)) x.2 by fun_prop).eventually
      (h.near.mono fun _ hy => hy.action d)
  have hm := mul_pos f.exit.scale h.1.good.valid.ready.ratio
  have ht : Q c x*(c*x.1.m)^2 = x.2 := div_mul_cancel₀ _ (pow_ne_zero _ hm.ne')
  have hd' : HasDerivAt (fun z : ℝ => z*(c*x.1.m)^2) ((c*x.1.m)^2) (Q c x) := by
    simpa using (hasDerivAt_id' (Q c x)).mul_const ((c*x.1.m)^2)
  refine (he.comp_of_eq (Q c x) hd' ht.symm).congr_of_eventuallyEq ?_
  exact Eventually.of_forall fun z => by
    simp only [Function.comp_apply,Q,mul_div_cancel_right₀ _ (pow_ne_zero _ hm.ne')]

end Both
end CrossZero.UpperArc
