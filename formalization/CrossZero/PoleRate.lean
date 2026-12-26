module

public import CrossZero.PoleGraph

@[expose] public section

/-! In the clock log(t), the distance to the invariant graph
satisfies w′=−rate*w, including at w=0. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Pole
open Horizontal Fiber Equator
open Saddle hiding ref tip
variable {a c l u s t v τ β : ℝ} {p : Settings} {z : Plane} {x : Family}
variable {r : Root c a l}
namespace Branch
variable (g : Branch r) {y : Node}

def proj (y : Node) : Family := (y.1,y.2.1)
def angle (y : Node) := g.g (proj y)-y.2.2
def den (y : Node) := grow c y.1 y.2.1 (g.angle y)
def diff (y : Node) := (1-y.2.1)*(y.1.a+slope c y.1*(g.g (proj y)+g.angle y))-
  slope c y.1*Peak.B c y.1*(g.g (proj y)+g.angle y)+
  y.2.1*slope c y.1*Peak.b c y.1-y.2.1^2*slope c y.1^2*Peak.d c y.1
def rate (y : Node) := (lastD g.g (proj y)*y.2.1*slope c y.1*(1-y.2.1)-g.diff y)/g.den y
def expo (p : Settings) := g.rate (Ramified.origin p)

@[simp] lemma proj_center (a : ℝ) : proj (center a) = tip a := rfl
@[fun_prop] lemma proj_c {n : ℕ∞ω} : ContDiff ℝ n proj := by unfold proj;fun_prop
@[simp] lemma angle0 : g.angle (center a) = 1/l := by
  rw [angle,proj_center,g.at_tip];exact sub_zero _
@[simp] lemma den0 : g.den (center a) = 1/l := by
  rw [den,g.angle0];change grow c (ref a) 0 _ = _;simp
lemma rate0 : g.rate (center a) = l^2-1 := by
  have hn := (one_div_pos.mpr r.ray.pos).ne'
  have hb : Peak.B c (ref a) = 0 := by simp [Peak.B,ref,atLimit,Settings.g]
  rw [rate,g.den0,diff,g.angle0,proj_center,g.at_tip]
  simp only [show (center a).1 = ref a from rfl,show (center a).2.1 = 0 from rfl,
    show (ref a).a = a from rfl,slope_ref,hb,mul_zero,zero_mul,one_mul,zero_pow,ne_eq,
    OfNat.ofNat_ne_zero,not_false_eq_true,add_zero,_root_.sub_zero,zero_sub,← two_mul,r.ray.tilt,
    neg_mul,neg_neg,mul_div_cancel_right₀ _ hn]
lemma expo0 : g.expo (ref a) = l^2-1 := g.rate0

lemma val_c : ContDiffAt ℝ 16 (fun y : Node => g.g (proj y)) (center a) :=
  g.smooth.comp (center a) (f := proj) proj_c.contDiffAt
lemma angle_c : ContDiffAt ℝ 16 g.angle (center a) := g.val_c.sub contDiffAt_snd.snd
lemma den_c : ContDiffAt ℝ 16 g.den (center a) := by
  have hs : ContDiffAt ℝ 16 (fun y : Node => slope c y.1) (center a) :=
    (slope_c c a 16).comp (center a) (f := @Prod.fst Settings Plane) contDiffAt_fst
  have hg := g.angle_c
  unfold den grow Peak.d Settings.m Settings.δ
  fun_prop

set_option maxHeartbeats 850000 in
lemma rate_c : ContDiffAt ℝ 15 g.rate (center a) := by
  have hs : ContDiffAt ℝ 15 (fun y : Node => slope c y.1) (center a) :=
    (slope_c c a 15).comp (center a) (f := @Prod.fst Settings Plane) contDiffAt_fst
  have hu : ContDiffAt ℝ 15 (fun y : Node => g.g (proj y)) (center a) := g.val_c.of_le (by norm_num)
  have hg : ContDiffAt ℝ 15 g.angle (center a) := g.angle_c.of_le (by norm_num)
  have hd : ContDiffAt ℝ 15 (fun y : Node => lastD g.g (proj y)) (center a) :=
    (lastD_smooth (n := 15) g.smooth).comp (center a) (f := proj) proj_c.contDiffAt
  unfold rate
  refine ContDiffAt.div ?_ (g.den_c.of_le (by norm_num))
    (g.den0.trans_ne (one_div_pos.mpr r.ray.pos).ne')
  unfold diff Peak.d Peak.B Peak.b Settings.m Settings.a Settings.b Settings.g Settings.δ
  fun_prop

lemma expo_c : ContDiffAt ℝ 15 g.expo (ref a) :=
  g.rate_c.comp (ref a) (f := fun p => (p,0,0)) (by fun_prop)

lemma balance (hd : 0 < g.den y)
    (he : lastD g.g (proj y)*(y.2.1*grow c y.1 y.2.1 (g.g (proj y))) =
      move c y.1 y.2.1 (g.g (proj y))) :
    (lastD g.g (proj y)*y.2.1+g.rate y*y.2.2)*g.den y = move c y.1 y.2.1 (g.angle y) := by
  rw [add_mul,mul_right_comm (g.rate y),rate,div_mul_cancel₀ _ hd.ne']
  simp only [den,diff,angle,grow,move,edge,loss] at he ⊢
  linear_combination he

end Branch
end CrossZero.UpperArc.Pole
