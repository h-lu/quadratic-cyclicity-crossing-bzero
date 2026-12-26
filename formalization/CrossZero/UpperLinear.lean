module

public import CrossZero.UpperTrace

@[expose] public section

/-! A full solution segment of the linear fast equation, with a
positive clock. The endpoint has X=-1/foot and Y=0. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc
open Horizontal
variable {a k s t T : ℝ}

def cart (k : ℝ) (z : Plane) : Plane := (-z.1*base k z.2,z.2)
def trace (a k T s : ℝ) := cart k (s,height a k T s)
def linear (a k : ℝ) (z : Plane) : Plane := (-1+a*z.1-k*z.2,z.1)

lemma Clear.trace_deriv (h : Clear a k s) (T : ℝ) :
    HasDerivAt (trace a k T) ((D a k s)⁻¹ • linear a k (trace a k T s)) s := by
  have hd := h.height_deriv T
  have he := ((hasDerivAt_id' s).neg.mul ((hd.const_mul k).const_add 1)).prodMk hd
  refine he.congr_deriv ?_
  have hp := h.pos
  simp only [linear,trace,cart,Prod.ext_iff,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Pi.neg_apply]
  constructor
  · field_simp
    unfold D base
    ring
  · ring

@[simp] lemma trace_zero (a k T : ℝ) : trace a k T 0 = (0,T) := by simp [trace,cart]

lemma Regular.trace_end (h : Regular k T) (a : ℝ) :
    trace a k T (root a k (E k T)) = (-root a k (E k T),0) := by
  simp [trace,cart,h.height_end]

lemma Regular.trace_left (h : Regular k T) (a : ℝ) (hs : 0 < s) :
    (trace a k T s).1 < 0 :=
  mul_neg_of_neg_of_pos (neg_neg_of_pos hs) (h.base_height a s)

abbrev Triple := Plane × ℝ
abbrev Quad := Triple × ℝ

def draw (x : Quad) := trace x.1.1.1 x.1.1.2 x.1.2 x.2

lemma Clear.draw_c (h : Clear a k s) (T : ℝ) (n : ℕ) :
    ContDiffAt ℝ n draw (((a,k),T),s) := by
  let x := (((a,k),T),s)
  let u := fun x : Quad => I x.1.1.1 x.1.1.2 x.2
  have hi : ContDiffAt ℝ n u x :=
    (h.I_c n).comp x (f := fun z => (z.1.1,z.2)) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  have hd : ContDiffAt ℝ n (fun x : Quad => drop x.1.1.2 (u x)) x :=
    (drop_c k (u x) n).comp x (f := fun z => (z.1.1.2,u z)) (contDiffAt_fst.fst.snd.prodMk hi)
  have hh : ContDiffAt ℝ n (fun z : Quad => height z.1.1.1 z.1.1.2 z.1.2 z.2) x :=
    contDiffAt_fst.snd.sub ((contDiffAt_const.add
      (contDiffAt_fst.fst.snd.mul contDiffAt_fst.snd)).mul hd)
  exact (contDiffAt_snd.neg.mul
    (contDiffAt_const.add (contDiffAt_fst.fst.snd.mul hh))).prodMk hh

lemma Regular.root_c (h : Regular k T) (a : ℝ) (n : ℕ) :
    ContDiffAt ℝ (n+1:ℕ) (fun z : Triple => root z.1.1 z.1.2 (E z.1.2 z.2)) ((a,k),T) := by
  have hE := (h.E_c (n+1)).comp ((a,k),T) (f := fun x => (x.1.2,x.2))
    (contDiffAt_fst.snd.prodMk contDiffAt_snd)
  exact (UpperArc.root_c a k h.E_pos n).comp ((a,k),T)
    (f := fun x => (x.1,E x.1.2 x.2)) (contDiffAt_fst.prodMk hE)

end CrossZero.UpperArc
