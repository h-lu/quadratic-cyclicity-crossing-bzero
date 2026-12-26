module

public import CrossZero.EquatorOpen
public import CrossZero.DoubleProjection

@[expose] public section

/-! Equation in reciprocal height and translated momentum at the
saddle to infinity transition. Time here runs from left to right. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Corner
open Horizontal Fiber Saddle
variable {c s t u v a w κ y : ℝ} {p : Settings} {x : Family} {z : Plane}

abbrev origin := atLimit 1 0
abbrev tip : Family := (origin,0)
abbrev Bundle := Settings × Plane
abbrev zeroX : Bundle := (origin,0,0)

def H (c : ℝ) (x : Family) := Equator.force c x.1 x.2
def A (c : ℝ) (x : Family) :=
  x.1.a+Peak.b c x.1*x.2-(1+2*Peak.B c x.1)*Peak.d c x.1*x.2^2
def C (c : ℝ) (p : Settings) := 1-Peak.B c p
def G (c : ℝ) (x : Family) (v : ℝ) := C c x.1*v^2-A c x*v+H c x
def field (c : ℝ) (x : Bundle) : Bundle := (0,x.2.1*x.2.2,G c (x.1,x.2.1) x.2.2)
def point (c : ℝ) (p : Settings) (z : Plane) : Plane :=
  (z.2/z.1-Peak.d c p*z.1,1/z.1)

@[simp] lemma H_base (c y : ℝ) : H c (origin,y) = y := by
  simp [H,Equator.force,origin,atLimit,Peak.n,Peak.b,Peak.d,Peak.B,Settings.m,Settings.k]
@[simp] lemma A_base (c y : ℝ) : A c (origin,y) = 1 := by
  simp [A,origin,atLimit,Peak.b,Peak.d,Settings.m,Settings.a]
@[simp] lemma C_base (c : ℝ) : C c origin = 1 := by
  simp [C,origin,atLimit,Peak.B,Settings.g]

variable {r : ℕ∞ω}

lemma H_c (c : ℝ) : ContDiff ℝ r (H c) := by
  unfold H Equator.force Peak.n Peak.b Peak.d Peak.B Settings.k Settings.a Settings.m
    Settings.b Settings.g Settings.δ
  fun_prop
lemma A_c (c : ℝ) : ContDiff ℝ r (A c) := by
  unfold A Peak.b Peak.d Peak.B Settings.a Settings.m Settings.b Settings.g Settings.δ
  fun_prop
lemma C_c (c : ℝ) : ContDiff ℝ r (C c) := by
  unfold C Peak.B Settings.g
  fun_prop

@[simp] lemma H_deriv (c y : ℝ) : lastD (H c) (origin,y) = 1 := by
  simp [lastD]

lemma point_jet (p : Settings) (ht : 0 < z.1) :
    Jet (point c p) z (field c (p,z)).2
      ((-z.1) • scaled c p (point c p z)) := by
  have hi := Jet.identity z (field c (p,z)).2
  have hx := (hi.snd.div hi.fst ht.ne').sub (hi.fst.scalar (Peak.d c p))
  have hy := (Jet.const _ _ (1:ℝ)).div hi.fst ht.ne'
  refine (hx.prod hy).change ?_
  simp only [field,point,G,H,A,C,Equator.force,Peak.n,Peak.b,Peak.B,Peak.d,
    Prod.ext_iff,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,scaled]
  constructor <;> field_simp <;> ring

lemma read_jet (hc : 0 < c) (hm : 0 < p.m) (ht : 0 < z.1) :
    Jet (original (c*p.m) ∘ point c p) z (field c (p,z)).2
      ((-z.1*(c*p.m)) • (p.actual c).field.eval (original (c*p.m) (point c p z))) := by
  rw [mul_smul]
  exact (jet_scale (original_jet hc hm _) _).comp (point_jet p ht)

lemma regular (hc : 0 < c) (hm : 0 < p.m) (ht : 0 < t) :
    (p.actual c).regular (Equator.top c (p,t)) ↔ 0 < H c (p,t) := by
  rw [Params.regular,and_iff_right (Equator.top_pos hc hm ht),H,Equator.force_eq hc hm ht,
    neg_mul,neg_pos]
  have hh : 0 < (c*p.m)^2*t^2 := by positivity
  exact ⟨fun h => mul_neg_of_pos_of_neg hh h,fun h => neg_of_mul_neg_right h hh.le⟩

end CrossZero.UpperArc.Corner
