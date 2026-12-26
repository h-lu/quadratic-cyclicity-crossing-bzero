module

public import CrossZero.UpperShoot

@[expose] public section

/-! Derivative of the original left shot in Q. The defining
first-hit identity is available on a full neighbourhood whenever
the passage is open. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Side
open Horizontal Saddle
variable {n N : ℕ} {K : Set BasePoint} {v c a k T d : ℝ}
  {b : Chart K (n+1)} {w : Weight b (N+1)} {x : Family}

def Live (f : Side w c v a k T) (x : Family) :=
  reaches c x ∧ ∀ᶠ y in 𝓝 x, f.Good y

lemma nearby (f : Side w c v a k T) : ∀ᶠ x in 𝓝 (atLimit a k,T), 0 < x.1.m →
    (∀ᶠ y in 𝓝 x, f.Good y) := by
  filter_upwards [eventually_eventually_nhds.mpr f.good] with x hx hm
  filter_upwards [hx,continuousAt_fst.fst.fst.eventually (lt_mem_nhds hm)] with y hy hy'
  exact hy hy'

namespace Live
variable {f : Side w c v a k T} (h : f.Live x)
include h

lemma good : f.Good x := h.2.self_of_nhds

lemma near : ∀ᶠ y in 𝓝 x, f.Live y := by
  have he : ContinuousAt f.entry x := continuousAt_fst.prodMk h.good.entry_c.continuousAt
  have hc : ContinuousAt f.tail x := h.good.tail_c.continuousAt.comp (f := f.entry) he
  filter_upwards [eventually_eventually_nhds.mpr h.2,
    hc.eventually (lt_mem_nhds (h.good.positive.mp h.1))] with y hy ht
  exact ⟨hy.self_of_nhds.positive.mpr ht,hy⟩

lemma value : left c x = b.floor c x.1 + f.tail x := h.good.value h.1

lemma openAt : f.openAt x := h.good.domain.mp h.1

lemma positive : 0 < f.tail x := h.good.positive.mp h.1

lemma entry_deriv : HasDerivAt (fun t => f.tail (x.1,t))
    (lastD (w.tail c (fixedV v)) (f.entry x) * lastD f.L x) x.2 :=
  (lastD_eq (g := w.tail c (fixedV v)) (x := (x.1,f.L x)) h.good.tail_c).comp_of_eq
    x.2 (lastD_eq h.good.entry_c) rfl

lemma left_deriv : HasDerivAt (fun t => left c (x.1,t))
    (lastD (w.tail c (fixedV v)) (f.entry x) * lastD f.L x) x.2 := by
  refine (h.entry_deriv.const_add (b.floor c x.1)).congr_of_eventuallyEq ?_
  exact (show ContinuousAt (fun t => (x.1,t)) x.2 by fun_prop).eventually
    (h.near.mono fun _ hy => hy.value)

lemma dFL : HasDerivAt (x.1.actual c).FL
    (lastD (w.tail c (fixedV v)) (f.entry x) * lastD f.L x * (c*x.1.m)^2) (Q c x) := by
  have hm := mul_pos f.exit.scale h.good.valid.ready.ratio
  have he : Q c x*(c*x.1.m)^2 = x.2 := div_mul_cancel₀ _ (pow_ne_zero _ hm.ne')
  have hd : HasDerivAt (fun z : ℝ => z*(c*x.1.m)^2) ((c*x.1.m)^2) (Q c x) := by
    simpa using (hasDerivAt_id' (Q c x)).mul_const ((c*x.1.m)^2)
  refine (h.left_deriv.comp_of_eq (Q c x) hd he.symm).congr_of_eventuallyEq ?_
  exact Eventually.of_forall fun z => by
    simp only [Function.comp_apply,left,Q,mul_div_cancel_right₀ _ (pow_ne_zero _ hm.ne')]

lemma tail_slope : 0 < lastD (w.tail c (fixedV v)) (f.entry x) :=
  (h.good.valid.oriented zero_lt_one h.good.range h.good.regular h.good.denominator h.openAt).1

lemma slope_neg : deriv (x.1.actual c).FL (Q c x) < 0 := by
  rw [h.dFL.deriv]
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h.tail_slope h.good.slope)
    (pow_pos (mul_pos f.exit.scale h.good.valid.ready.ratio) _)

lemma dot_pos : 0 < dot (w.tail c (fixedV v)) (f.entry x) :=
  mul_pos h.good.sign h.tail_slope

lemma dFL_factor :
    -deriv (x.1.actual c).FL (Q c x) =
      dot (w.tail c (fixedV v)) (f.entry x)*(-lastD f.L x/f.L x)*(c*x.1.m)^2 := by
  rw [h.dFL.deriv,dot]
  change -(_*_*_) = f.L x*_*_*_
  have hp := h.good.sign
  field_simp

end Live
end CrossZero.UpperArc.Side
