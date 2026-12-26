module

public import CrossZero.PoleRoot

@[expose] public section

/-! The outgoing invariant graph at infinity, with an exact
specialization whenever the moving angular root is an invariant ray. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Pole
open Horizontal Fiber Equator
open Saddle hiding ref tip
variable {a c l u s t v τ β : ℝ} {p : Settings} {z : Plane} {x : Family}
variable {r : Root c a l}
abbrev Node := Ramified.State Settings
def center (a : ℝ) : Node := Ramified.origin (ref a)

namespace Root
variable (r : Root c a l)

def lift (z : Node) := r.E z.1+z.2.1*z.2.2
def U (z : Node) := grow c z.1 z.2.1 (r.lift z)
def V (z : Node) := z.2.2*(z.1.a+slope c z.1*(1-Peak.B c z.1)*(r.lift z+r.E z.1))-
  loss c z.1 z.2.1 (r.lift z)

set_option maxHeartbeats 800000 in
lemma smooth_uv : ContDiffAt ℝ 16 r.U (center a) ∧ ContDiffAt ℝ 16 r.V (center a) := by
  have hs : ContDiffAt ℝ 16 (fun z : Node => slope c z.1) (center a) :=
    (slope_c c a 16).comp (center a) (f := @Prod.fst Settings Plane) contDiffAt_fst
  have hr : ContDiffAt ℝ 16 (fun z : Node => r.E z.1) (center a) :=
    r.smooth.comp (center a) (f := @Prod.fst Settings Plane) contDiffAt_fst
  have hu : ContDiffAt ℝ 16 r.lift (center a) := hr.add (contDiffAt_snd.fst.mul contDiffAt_snd.snd)
  unfold U V grow loss Peak.d Peak.b Peak.B Settings.a Settings.m Settings.b Settings.g Settings.δ
  constructor <;> fun_prop

@[simp] lemma U_face (m : ℝ) : r.U (ref a,0,m) = 1/l := by simp [U,lift,r.base]
@[simp] lemma V_face (m : ℝ) : r.V (ref a,0,m) = m*(-(l^2-1)*(1/l)) := by
  simp only [V,lift,zero_mul,add_zero,r.base,loss_ref,r.ray.zero,slope_ref]
  have hb : Peak.B c (ref a) = 0 := by simp [Peak.B,ref,atLimit,Settings.g]
  simp only [hb,_root_.sub_zero,one_mul,← two_mul,show (ref a).a = a from rfl,r.ray.tilt]

lemma deriv : HasDerivAt (fun m => r.V (ref a,0,m)/r.U (ref a,0,m)) (-(l^2-1)) 0 := by
  have hn := (one_div_pos.mpr r.ray.pos).ne'
  simp only [U_face,V_face,← mul_assoc,mul_div_cancel_right₀ _ hn]
  simpa only [one_mul] using (hasDerivAt_id' (0:ℝ)).mul_const (-(l^2-1))

lemma factor : ∀ᶠ p in 𝓝 (ref a), ∀ t m : ℝ,
    move c p t (r.E p+t*m) = t*r.V (p,t,m) := by
  filter_upwards [r.zero] with p hp t m
  simp only [move,V,lift,edge] at hp ⊢
  linear_combination hp

end Root

structure Branch (r : Root c a l) where
  g : Family → ℝ
  base : ∀ p, g (p,0) = r.E p
  smooth : ContDiffAt ℝ 16 g (tip a)
  line : ∀ᶠ x in 𝓝 (tip a), (∀ t, loss c x.1 t (r.E x.1) = 0) → g x = r.E x.1
  ode : ∀ᶠ x in 𝓝 (tip a), lastD g x * (x.2*grow c x.1 x.2 (g x)) = move c x.1 x.2 (g x)

theorem branch (r : Root c a l) : Nonempty (Branch r) := by
  obtain ⟨g,hg,_,hc,hl,hi⟩ := moving_graph (n := 16) (p := ref a) (s := 0)
    (x := fun _ => 0) (y := r.E) (X := fun p t u => t*grow c p t u) (Y := move c)
    (U := r.U) (V := r.V) (a := l^2-1) (by decide) contDiffAt_const r.smooth
    r.ray.exponent.le r.smooth_uv.1 r.smooth_uv.2 (by rw [r.U_face];exact (one_div_pos.mpr r.ray.pos).ne')
    (by simp) r.deriv (r.factor.mono fun p hp t m => by rw [zero_add];exact ⟨rfl,hp t m⟩)
  refine ⟨⟨g,hg,hc,?_,hi⟩⟩
  filter_upwards [hl] with x hx he
  simpa using hx (fun t => by simp [Root.V,Root.lift,he])

namespace Branch
variable (g : Branch r)

@[simp] lemma at_tip : g.g (tip a) = 1/l := by rw [tip,g.base,r.base]

lemma const_ref : ∀ᶠ t : ℝ in 𝓝 0, g.g (ref a,t) = 1/l := by
  have ht : Tendsto (fun t : ℝ => (ref a,t)) (𝓝 0) (𝓝 (tip a)) :=
    continuousAt_const.prodMk continuousAt_id
  filter_upwards [ht.eventually g.line] with t ht
  exact (ht (fun u => by simp only [r.base,loss_ref,r.ray.zero])).trans r.base

end Branch
end CrossZero.UpperArc.Pole
