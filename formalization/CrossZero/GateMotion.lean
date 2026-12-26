module

public import CrossZero.UpperGates

@[expose] public section

/-! Derivatives along a decreasing height parameter. The positive
factor in the angular clock need not be differentiable. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc
open Horizontal Saddle
variable {a k c v Q ε l r t d : ℝ} {K : Set BasePoint} {n N : ℕ}
    {b : Chart K (n+1)} {w : Weight b (N+1)} {p : Settings}
variable {q y z u j m : ℝ → ℝ}

structure Motion (m y u : ℝ → ℝ) (t : ℝ) : Prop where
  clock : 0 < m t
  speed : 0 < u t
  deriv : HasDerivAt y (y t*u t/m t) t

def cap (w : Weight b (N+1)) (c v d : ℝ) (p : Settings) (l : ℝ) :=
  w.reciprocal c d (fixedV v) (p,l)

def cost (w : Weight b (N+1)) (c v d : ℝ) (p : Settings) (l : ℝ) :=
  w.J c d (fixedV v) (p,l)

namespace Gate
variable (h : Gate w c v p Q l)
include h

lemma cap_pos (hd : 0 < d) (hr : HitAt p c Q) : 0 < cap w c v d p l :=
  (h.active.choose_spec.1.oriented hd h.range h.regular h.denominator (h.domain.mp hr)).2.2

lemma dot_pos (hr : HitAt p c Q) : 0 < dot (w.tail c (fixedV v)) (p,l) :=
  mul_pos h.sign (h.active.choose_spec.1.oriented one_pos h.range h.regular
    h.denominator (h.domain.mp hr)).1

omit h in
lemma J_deriv (h : Gate w c v p Q (y t)) (hr : HitAt p c Q) (hd : 0 < d)
    (hm : Motion m y u t) :
    HasDerivAt (fun s => cost w c v d p (y s)) (-1/m t*(u t/cap w c v d p (y t))) t := by
  have hj : dot (w.J c d (fixedV v)) (p,y t) < 0 :=
    (h.active.choose_spec.1.oriented hd h.range h.regular h.denominator (h.domain.mp hr)).2.1
  have he : cap w c v d p (y t) = -1/dot (w.J c d (fixedV v)) (p,y t) :=
    h.active.choose_spec.1.reciprocal_eq d h.range h.regular (h.domain.mp hr)
  have hn : lastD (w.J c d (fixedV v)) (p,y t) ≠ 0 :=
    (neg_of_mul_neg_right hj h.sign.le).ne
  have ht : HasDerivAt (cost w c v d p)
      (lastD (w.J c d (fixedV v)) (p,y t)) (y t) :=
    (differentiableAt_of_deriv_ne_zero hn).hasDerivAt
  refine (ht.comp t hm.deriv).congr_deriv ?_
  rw [he,dot]
  simp only [div_eq_mul_inv,mul_inv,inv_neg,inv_one,inv_inv]
  ring

omit h in
lemma arrival_deriv (hg : ∀ᶠ s in 𝓝 t, Gate w c v p (q s) (y s) ∧ HitAt p c (q s))
    (hm : Motion m y u t) :
    HasDerivAt (fun s => (p.actual c).FL (q s))
      (dot (w.tail c (fixedV v)) (p,y t)*u t/m t) t := by
  have h₁ := hg.self_of_nhds.1
  have hd := (lastD_eq (g := w.tail c (fixedV v)) (x := (p,y t)) h₁.tail_c).comp t hm.deriv
  apply ((hd.const_add (b.floor c p)).congr_deriv ?_).congr_of_eventuallyEq
  · exact hg.mono fun _ h => h.1.value h.2
  rw [dot]
  dsimp
  ring

omit h in
lemma dFL {q' : ℝ} (hg : ∀ᶠ s in 𝓝 t, Gate w c v p (q s) (y s) ∧ HitAt p c (q s))
    (hm : Motion m y u t) (hq : HasDerivAt q q' t) (hh : q' < 0)
    (hs : deriv (p.actual c).FL (q t) < 0) :
    -deriv (p.actual c).FL (q t) =
      dot (w.tail c (fixedV v)) (p,y t)*u t*(-1/(m t*q')) := by
  have he := ((differentiableAt_of_deriv_ne_zero hs.ne).hasDerivAt.comp t hq).unique
    (arrival_deriv hg hm)
  have ht := hm.clock
  field_simp [hh.ne]
  field_simp at he
  linarith

omit h in
lemma log_FL {q' : ℝ} (hg : ∀ᶠ s in 𝓝 t, Gate w c v p (q s) (y s) ∧ HitAt p c (q s))
    (hm : Motion m y u t) (hq : HasDerivAt q q' t) (hh : q' < 0)
    (hs : deriv (p.actual c).FL (q t) < 0) (d : ℝ) :
    d*Real.log (-deriv (p.actual c).FL (q t)) =
      -cost w c v d p (y t)+d*Real.log (u t)+d*Real.log (-1/(m t*q')) := by
  have hp := hg.self_of_nhds.1.dot_pos hg.self_of_nhds.2
  have ht : 0 < -1/(m t*q') := div_pos_of_neg_of_neg (by norm_num) (mul_neg_of_pos_of_neg hm.clock hh)
  rw [dFL hg hm hq hh hs,Real.log_mul (mul_pos hp hm.speed).ne' ht.ne',Real.log_mul hp.ne' hm.speed.ne']
  unfold cost Weight.J
  ring

end Gate
end CrossZero.UpperArc
