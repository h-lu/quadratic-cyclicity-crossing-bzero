module

public import CrossZero.TriangleAxis
public import CrossZero.EquatorFlight
public import CrossZero.PeakField

@[expose] public section

/-! A radial coordinate t=1/(1+τY) adapted to the invariant triangle,
and angular coordinate u=−tX. Time is multiplied by τt. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Pole
open Horizontal Fiber Equator
open Saddle hiding ref
variable {a c l u s t v τ β : ℝ} {p : Settings} {z : Plane} {x : Family}

def slope (c : ℝ) (p : Settings) := p.k*q₀ ((c*p.m)^2*p.k)
def H (c : ℝ) (p : Settings) := 1+(c*p.m)^2*slope c p
def edge (c : ℝ) (p : Settings) (u : ℝ) :=
  H c p + p.a*u + slope c p*(1-Peak.B c p)*u^2
def loss (c : ℝ) (p : Settings) (t u : ℝ) :=
  1+2*(c*p.m)^2*slope c p+p.a*u+slope c p*u^2-slope c p*Peak.b c p*u+
    slope c p^2*Peak.d c p*u*t
def grow (c : ℝ) (p : Settings) (t u : ℝ) :=
  slope c p*(u*(1-t)-slope c p*Peak.d c p*t^2)
def move (c : ℝ) (p : Settings) (t u : ℝ) := edge c p u - t*loss c p t u
def loc (c : ℝ) (p : Settings) (z : Plane) : Plane :=
  (-z.2/z.1,(1-z.1)/(slope c p*z.1))
def rhs (c : ℝ) (p : Settings) (z : Plane) : Plane :=
  (z.1*grow c p z.1 z.2,move c p z.1 z.2)

@[simp] lemma slope_ref (c a : ℝ) : slope c (ref a) = 1 := by
  norm_num [slope,ref,atLimit,Settings.k,Settings.m,q₀]

lemma slope_c (c a : ℝ) (n : ℕ) : ContDiffAt ℝ n (slope c) (ref a) := by
  have hc := (Center.shape_c c 1 0 n).comp (ref a) (f := fun p : Settings => ((p.m,p.k),(0:ℝ)))
    (by unfold Settings.m Settings.k;fun_prop)
  exact contDiffAt_snd.fst.fst.mul hc

lemma slope_ok (c a : ℝ) : ∀ᶠ p in 𝓝 (ref a),
    0 < slope c p ∧ p.k = slope c p*H c p := by
  have hc : Continuous (fun p : Settings => 1+4*((c*p.m)^2*p.k)) := by
    unfold Settings.m Settings.k;fun_prop
  filter_upwards [(slope_c c a 1).continuousAt.eventually (lt_mem_nhds (a := 0) (by simp)),
    hc.continuousAt.eventually (lt_mem_nhds (a := 0) (by simp [ref]))] with p h hp
  refine ⟨h,?_⟩
  rw [H,slope,← mul_assoc ((c*p.m)^2),mul_assoc p.k,q₀_identity hp.le,mul_one]

@[simp] lemma grow_ref (c a t u : ℝ) : grow c (ref a) t u = u*(1-t) := by
  rw [grow,slope_ref];simp [Peak.d,ref]
@[simp] lemma edge_ref (c a u : ℝ) : edge c (ref a) u = 1+a*u+u^2 := by
  rw [edge,H,slope_ref]
  simp [Peak.B,ref,atLimit,Settings.a,Settings.g]
@[simp] lemma loss_ref (c a t u : ℝ) : loss c (ref a) t u = 1+a*u+u^2 := by
  rw [loss,slope_ref]
  simp [Peak.b,Peak.d,ref,atLimit,Settings.a,Settings.m]

set_option maxHeartbeats 1200000 in
lemma loc_jet (hk : p.k = slope c p*H c p) (he : 0 < slope c p) (ht : 0 < z.1) :
    Jet (loc c p) z (rhs c p z) ((slope c p*z.1) • scaled c p (loc c p z)) := by
  have hi := Jet.identity z (rhs c p z)
  have hx := hi.snd.neg.div hi.fst ht.ne'
  have hy := ((Jet.const _ _ 1).sub hi.fst).div (hi.fst.scalar (slope c p)) (mul_pos he ht).ne'
  refine (hx.prod hy).change ?_
  simp only [Prod.ext_iff,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,loc,rhs,scaled,move,grow,
    edge,loss,Peak.b,Peak.d,Peak.B,hk,H]
  constructor <;> field_simp <;> ring

def readOut (c : ℝ) (p : Settings) (z : Plane) := original (c*p.m) (loc c p z)
lemma read_jet (hc : 0 < c) (hm : 0 < p.m) (hk : p.k = slope c p*H c p)
    (he : 0 < slope c p) (ht : 0 < z.1) (r : ℝ) :
    Jet (readOut c p) z (r • rhs c p z)
      ((r*(slope c p*z.1)*(c*p.m)) • (p.actual c).field.eval (readOut c p z)) := by
  refine (jet_scale ((jet_scale (original_jet hc hm (loc c p z)) _).comp
    (loc_jet hk he ht)) r).change ?_
  rw [smul_smul,smul_smul,mul_assoc];rfl

end CrossZero.UpperArc.Pole
