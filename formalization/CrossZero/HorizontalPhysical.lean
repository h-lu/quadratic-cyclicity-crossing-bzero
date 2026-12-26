module

public import CrossZero.HorizontalChart

@[expose] public section

/-! The scaled equations are obtained from the original quadratic
vector field, with a positive clock on the left half-plane. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Horizontal
open Fiber

def den (c : ℝ) (y : BasePoint) := c^2*y.u*(y.1.m+y.u)
def plane (x : State) : Plane := (-1/(x.1*x.2.1.u),x.2.2/den x.1 x.2.1-1)

variable {y : BasePoint} {c v : ℝ}

@[simp] lemma q_plane (c : ℝ) (y : BasePoint) (v : ℝ) :
    q (plane (c,y,v)) = v/den c y := by simp [plane,q]

lemma plane_sign (hc : 0 < c) (hu : 0 < y.u) (v : ℝ) :
    (plane (c,y,v)).1 < 0 :=
  div_neg_of_neg_of_pos (by norm_num) (mul_pos hc hu)

lemma den_pos (hc : 0 < c) (hu : 0 < y.u) (hm : 0 ≤ y.1.m) :
    0 < den c y := by unfold den; positivity

lemma x_speed (hc : 0 < c) (hu : 0 < y.u) (hm : 0 ≤ y.1.m) (hy : y.physical) (v : ℝ) :
    W c y v = (c*y.u)^2 * ((y.1.actual c).field.eval (plane (c,y,v))).1 := by
  have hs : 0 < y.1.m+y.u := by positivity
  rw [Params.field,Y_eval]
  simp only [Settings.actual,Params.B,Params.k,Params.b,Params.α,q_plane]
  change W c y v = (c*y.u)^2 * (1-v/den c y-(c*y.1.m)^2*y.1.k*(v/den c y)^2+
    (c*y.1.b+c*y.1.m*y.1.a*(v/den c y))*(-1/(c*y.u))+c^2*y.1.g*(-1/(c*y.u))^2)
  unfold W polynomial tilt den
  rw [hy]
  field_simp
  ring

lemma den_jet (hy : y.physical) (hu : 0 < y.u) (hm : 0 ≤ y.1.m) (c v : ℝ) :
    Jet (fun x : State => den x.1 x.2.1) (c,y,v) (field (c,y,v))
      ((2-y.χ)*W c y v*den c y) := by
  have hi := Jet.identity ((c,y,v) : State) (field (c,y,v))
  have ha := hi.snd.fst.snd.fst
  have hb := hi.snd.fst.fst.fst.fst
  refine (((hi.fst.pow 2).mul ha).mul (hb.add ha)).change ?_
  have hs : 0 < y.1.m+y.u := by positivity
  change c^2*y.u*(W c y v*0+W c y v*y.u)+
    (c^2*(W c y v*y.u)+((2:ℕ):ℝ)*c^(2-1:ℕ)*0*y.u)*(y.1.m+y.u) = _
  rw [hy,den]
  field_simp
  ring

lemma plane_jet (hc : 0 < c) (hu : 0 < y.u) (hm : 0 ≤ y.1.m) (hy : y.physical) (v : ℝ) :
    Jet plane (c,y,v) (field (c,y,v)) ((c*y.u) • (y.1.actual c).field.eval (plane (c,y,v))) := by
  have hi := Jet.identity ((c,y,v) : State) (field (c,y,v))
  have hx := hi.fst.mul hi.snd.fst.snd.fst
  have hn := mul_pos hc hu
  have hd := den_pos hc hu hm
  have hj := (Jet.const _ _ (-1:ℝ)).div hx hn.ne'
  have hq := (hi.snd.snd.div (den_jet hy hu hm c v) hd.ne').sub (Jet.const _ _ 1)
  refine (hj.prod hq).change ?_
  refine Prod.ext ?_ ?_
  · change (0*(c*y.u)- -1*(c*(W c y v*y.u)+0*y.u))/(c*y.u)^2 =
      c*y.u*((y.1.actual c).field.eval (plane (c,y,v))).1
    rw [x_speed hc hu hm hy]
    field_simp
    ring
  · rw [Prod.smul_snd,smul_eq_mul,Params.field,Y_eval]
    change (vertical c y v*den c y-v*((2-y.χ)*W c y v*den c y))/(den c y)^2-0 =
      c*y.u*((-1/(c*y.u))*q (plane (c,y,v))+y.1.δ)
    rw [q_plane,vertical,show force c y = c*y.u*y.1.δ*den c y by unfold force den;ring]
    field_simp
    ring

lemma physical_mix (y : BasePoint) (hy : y.physical) (hs : y.1.m+y.u ≠ 0) (a b : ℝ) :
    y.1.m*a+y.u*b = (y.1.m+y.u)*(y.χ*a+(1-y.χ)*b) := by
  rw [hy]
  field_simp
  ring

def mix (y : BasePoint) (v : Plane) := y.χ*v.1+(1-y.χ)*v.2

def gammaFactor (A : Point → Plane) (x : Point) :=
  mix x.2 (1+(A x).1,1+(A x).2)

lemma graph_factor (A : Point → Plane) (c : ℝ) (hy : y.physical) (hs : y.1.m+y.u ≠ 0) :
    graph A (c,y) = force c y * gammaFactor A (c,y) := by
  unfold graph value gammaFactor mix force pre
  dsimp only
  rw [physical_mix y hy hs]
  ring

lemma graph_height (A : Point → Plane) (hc : 0 < c) (hu : 0 < y.u)
    (hm : 0 ≤ y.1.m) (hy : y.physical) :
    q (plane (c,y,graph A (c,y))) = c*y.1.δ*y.u*gammaFactor A (c,y) := by
  have hs := add_pos_of_nonneg_of_pos hm hu
  rw [q_plane,graph_factor A _ hy hs.ne',force,den]
  field_simp

end CrossZero.Horizontal
