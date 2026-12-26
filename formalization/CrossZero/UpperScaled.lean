module

public import CrossZero.UpperSection

@[expose] public section

/-! Exact time change for the upper chart. The polynomial field in
(X,Y) retains the constant and drift terms. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc
open Horizontal Fiber
variable {p : Settings} {c h a k T : ℝ} {z : Plane}

def scaled (c : ℝ) (p : Settings) (z : Plane) : Plane :=
  (z.2*(-1+p.a*z.1-p.k*z.2)+(c*p.m)^2+(c*p.m)*c*p.b*z.1+c^2*p.g*z.1^2,
   z.1*z.2+(c*p.m)^3*p.δ)

@[simp] lemma scaled_zero (c a k : ℝ) (z : Plane) :
    scaled c (atLimit a k) z = z.2 • linear a k z := by
  simp [scaled,atLimit,linear,Settings.m,Settings.δ,Settings.g,Settings.a,Settings.k,Settings.b,
    mul_comm]

lemma original_q (h : ℝ) (z : Plane) : q (original h z) = z.2/h^2 := by
  unfold original q
  simp

lemma original_jet (hc : 0 < c) (hm : 0 < p.m) (z : Plane) :
    Jet (original (c*p.m)) z (scaled c p z)
      ((c*p.m) • (p.actual c).field.eval (original (c*p.m) z)) := by
  have hi := Jet.identity z (scaled c p z)
  have hh := mul_pos hc hm
  have hx := hi.fst.div (Jet.const _ _ (c*p.m)) hh.ne'
  have hy := (hi.snd.div (Jet.const _ _ ((c*p.m)^2)) (pow_ne_zero _ hh.ne')).sub (Jet.const _ _ 1)
  refine (hx.prod hy).change ?_
  rw [Params.field,Y_eval,original_q]
  simp only [Prod.ext_iff,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,original,scaled,Settings.actual,
    Params.B,Params.k,Params.α,Params.b,Params.δ]
  constructor <;> field_simp <;> ring

def startPoint (c : ℝ) (p : Settings) (T : ℝ) : Plane :=
  ((c*p.m)^3*p.δ/(T*base p.k T),T)

@[simp] lemma start_limit (c a k T : ℝ) : startPoint c (atLimit a k) T = (0,T) := by
  simp [startPoint]

lemma start_original (hc : 0 < c) (hm : 0 < p.m) (ht : Regular p.k T) :
    original (c*p.m) (cart p.k (startPoint c p T)) =
      upperTurn p.δ (T/(c*p.m)^2) := by
  refine Prod.ext ?_ rfl
  have hb := ht.2
  have hp := ht.1
  simp only [original,cart,startPoint,upperTurn]
  field_simp

lemma start_c {n : ℕ∞ω} (c : ℝ) (ht : Regular p.k T) :
    ContDiffAt ℝ n (fun u : Settings × ℝ => startPoint c u.1 u.2) (p,T) := by
  have hn := (mul_pos ht.1 ht.2).ne'
  unfold startPoint base Settings.m Settings.δ Settings.k
  fun_prop (disch := exact hn)

end CrossZero.UpperArc
