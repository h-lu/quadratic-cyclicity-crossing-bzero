module

public import CrossZero.UpperOpen

@[expose] public section

/-! The chart W=sY and u=-X/(1+Y), with s the reciprocal
height of the turn. Both components of the field and the new
clock extend smoothly to s=0 for W>0. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Equator
open Horizontal Fiber
variable {p : Settings} {c s a u T : ℝ} {z : Plane} {x : Family}

def ref (a : ℝ) := atLimit a 1
def tip (a : ℝ) : Family := (ref a,0)
def start (c : ℝ) (x : Family) : Plane :=
  ((c*x.1.m)^3*x.1.δ*x.2^2/(x.2+1),1)
def xy (s : ℝ) (z : Plane) : Plane := cart 1 (z.1,z.2/s)
def X (s : ℝ) (z : Plane) := -z.1*(s+z.2)
def vec (c : ℝ) (x : Family) (z : Plane) : Plane :=
  (z.2*(-x.2+x.1.a*X x.2 z-x.1.k*z.2)+(c*x.1.m*x.2)^2+
      (c*x.1.m)*c*x.1.b*x.2*X x.2 z+c^2*x.1.g*X x.2 z^2,
   X x.2 z*z.2+(c*x.1.m)^3*x.1.δ*x.2^2)

def speed (c : ℝ) (x : Family) (z : Plane) :=
  -((vec c x z).1+z.1*(vec c x z).2)/(x.2+z.2)

def step (c : ℝ) (x : Family) (z : Plane) : Plane :=
  (1,(vec c x z).2/speed c x z)

lemma clear (ha : -2 < a) (hu : 0 ≤ u) : Clear a 1 u := by
  refine ⟨hu,fun t ht => ?_⟩
  unfold D
  rcases ht.1.eq_or_lt with h|h
  · simp [← h]
  nlinarith [mul_pos (sub_pos.mpr ha) h,sq_nonneg (t-1)]

lemma vec_scaled (c : ℝ) (hs : 0 < x.2) (z : Plane) :
    vec c x z = x.2^2 • scaled c x.1 (xy x.2 z) := by
  simp only [vec,X,scaled,xy,cart,base,Prod.ext_iff,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  constructor <;> field_simp

lemma speed_face (c a s : ℝ) (hz : 0 < s+z.2) :
    speed c (ref a,s) z = z.2*D a 1 z.1 := by
  simp [speed,vec,X,ref,atLimit,Settings.m,Settings.δ,Settings.g,Settings.b,Settings.a,Settings.k,D]
  field_simp
  ring

lemma step_face (c a s : ℝ) (hz : 0 < s+z.2) (hw : 0 < z.2) :
    step c (ref a,s) z = (1,-z.1*(s+z.2)/D a 1 z.1) := by
  rw [step,speed_face _ _ _ hz]
  refine Prod.ext rfl ?_
  simp only [vec,X,ref,atLimit,Settings.m,mul_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_mul,add_zero]
  rw [mul_comm _ z.2,mul_div_mul_left _ _ hw.ne']

lemma xy_jet (hs : 0 < x.2) (hz : 0 < x.2+z.2) (hv : 0 < speed c x z) :
    Jet (xy x.2) z (step c x z)
      ((x.2/speed c x z) • scaled c x.1 (xy x.2 z)) := by
  have hi := Jet.identity z (step c x z)
  have hy := hi.snd.div (Jet.const _ _ x.2) hs.ne'
  refine ((hi.fst.neg.mul ((Jet.const _ _ 1).add (hy.scalar 1))).prod hy).change ?_
  have he : speed c x z*(x.2+z.2) = -((vec c x z).1+z.1*(vec c x z).2) :=
    div_mul_cancel₀ _ hz.ne'
  rw [vec_scaled c hs] at he
  simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at he
  simp only [Prod.ext_iff,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,step,vec_scaled c hs]
  constructor
  · field_simp
    linear_combination -x.2*he
  · field_simp
    ring

def read (c : ℝ) (x : Family) (z : Plane) := original (c*x.1.m) (xy x.2 z)

lemma read_jet (hc : 0 < c) (hm : 0 < x.1.m) (hs : 0 < x.2)
    (hz : 0 < x.2+z.2) (hv : 0 < speed c x z) (u : ℝ) :
    Jet (read c x) z (u • step c x z)
      ((u*x.2*(c*x.1.m)/speed c x z) • (x.1.actual c).field.eval (read c x z)) := by
  refine (jet_scale ((jet_scale (original_jet hc hm (xy x.2 z)) _).comp
    (xy_jet hs hz hv)) u).change ?_
  rw [smul_smul,smul_smul]
  congr 1
  ring

def top (c : ℝ) (x : Family) := (1/x.2)/(c*x.1.m)^2

lemma start_eq (hc : 0 < c) (hm : 0 < x.1.m) (hs : 0 < x.2) :
    read c x (start c x) = upperTurn x.1.δ (top c x) := by
  refine Prod.ext ?_ rfl
  simp only [read,original,xy,cart,base,start,upperTurn,top]
  field_simp

end CrossZero.UpperArc.Equator
