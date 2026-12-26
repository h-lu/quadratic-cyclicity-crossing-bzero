module

public import CrossZero.ProjectionInverse
public import CrossZero.Height

@[expose] public section

/-! Left horizontal passage. Choose the inverse-abscissa scale c
small, then fix it. Thus h = c m, u = −1/(cx), χ = m/(m+u),
V = c² u (m+u) q. The exit at u = 1 has fixed abscissa −1/c.
The right-hand passage uses reflection and reversed time. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Horizontal
open Fiber

abbrev Settings := Plane × Plane × Plane
abbrev BasePoint := Settings × Plane
abbrev Point := ℝ × BasePoint
abbrev State := ℝ × BasePoint × ℝ

namespace Settings
abbrev m (p : Settings) := p.1.1
abbrev a (p : Settings) := p.1.2
abbrev k (p : Settings) := p.2.1.1
abbrev b (p : Settings) := p.2.1.2
abbrev g (p : Settings) := p.2.2.1
abbrev δ (p : Settings) := p.2.2.2

def actual (p : Settings) (c : ℝ) : Params :=
  (c^2*p.g,(c*p.m)^2*p.k,c*p.m*p.a,c*p.b,p.δ)
end Settings

namespace BasePoint
abbrev u (y : BasePoint) := y.2.1
abbrev χ (y : BasePoint) := y.2.2
def physical (y : BasePoint) : Prop := y.χ = y.1.m/(y.1.m+y.u)
end BasePoint

def Z (y : BasePoint) : BasePoint := (0,y.u,-y.χ*(1-y.χ))

def logistic (χ t : ℝ) := χ+(1-χ)*Real.exp t

def move (q : BasePoint × ℝ) : BasePoint :=
  (q.1.1,q.1.u*Real.exp q.2,q.1.χ/logistic q.1.χ q.2)

def polynomial (y : BasePoint) := y.u^2 - y.1.b*y.u + y.1.g

def tilt (y : BasePoint) := 1-y.χ+y.1.a*y.χ

def W (c : ℝ) (y : BasePoint) (v : ℝ) :=
  c^2*polynomial y - v*(tilt y + y.1.k*y.χ^2*v)

def force (c : ℝ) (y : BasePoint) := c^3*y.1.δ*y.u^2*(y.1.m+y.u)

def vertical (c : ℝ) (y : BasePoint) (v : ℝ) :=
  v*(-1+(2-y.χ)*W c y v)+force c y

def field (x : State) : State :=
  (0,W x.1 x.2.1 x.2.2 • Z x.2.1,vertical x.1 x.2.1 x.2.2)

variable {n : ℕ∞ω}

@[simp] lemma logistic_zero (χ : ℝ) : logistic χ 0 = 1 := by
  simp [logistic]

@[simp] lemma move_zero (y : BasePoint) : move (y,0) = y := by
  simp [move,BasePoint.χ,BasePoint.u]

@[fun_prop] lemma cmZ : ContDiff ℝ n Z := by
  unfold Z BasePoint.u BasePoint.χ
  fun_prop

lemma move_smooth (y : BasePoint) : ContDiffAt ℝ n move (y,0) := by
  have h : logistic y.χ 0 ≠ 0 := by simp
  unfold move
  refine contDiffAt_fst.fst.prodMk
    ((contDiffAt_fst.snd.fst.mul contDiffAt_snd.exp).prodMk
      (contDiffAt_fst.snd.snd.div (g := fun q : BasePoint × ℝ => logistic q.1.χ q.2) ?_ h))
  unfold logistic BasePoint.χ
  fun_prop

@[fun_prop] lemma cmW : ContDiff ℝ n (fun x : State => W x.1 x.2.1 x.2.2) := by
  unfold W polynomial tilt BasePoint.u BasePoint.χ Settings.k Settings.a Settings.g Settings.b
  fun_prop

lemma cmW_comp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c v : E → ℝ} {y : E → BasePoint} (hc : ContDiff ℝ n c)
    (hy : ContDiff ℝ n y) (hv : ContDiff ℝ n v) :
    ContDiff ℝ n (fun x => W (c x) (y x) (v x)) :=
  cmW.comp (f := fun x => (c x,y x,v x)) (hc.prodMk (hy.prodMk hv))

lemma move_jet (q : BasePoint × ℝ) (a b : ℝ) (h : logistic q.1.χ q.2 ≠ 0) :
    Jet move q (a • Z q.1,b) ((a+b) • Z (move q)) := by
  let v := (a • Z q.1,b)
  have hi := Jet.identity q v
  have hu := hi.fst.snd.fst
  have hx := hi.fst.snd.snd
  have he := hi.snd.exp
  have hd := hx.add (((Jet.const q v (1:ℝ)).sub hx).mul he)
  have ht := hx.div hd h
  refine (hi.fst.fst.prod ((hu.mul he).prod ht)).change ?_
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [v,Z]
  · simp only [v,Z,move,BasePoint.u,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  · simp only [v,Z,move,BasePoint.χ,logistic,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at *
    field_simp
    ring

theorem action (K : Set BasePoint) : Action Z move K := by
  intro y _
  have hc : ContinuousAt (fun q : BasePoint × ℝ => logistic q.1.χ q.2) (y,0) := by
    unfold logistic BasePoint.χ
    fun_prop
  filter_upwards [hc.eventually_ne (show logistic y.χ 0 ≠ 0 by simp)] with q hq
  exact ⟨move_zero _,fun a b => move_jet _ a b hq⟩

lemma physical_move (y : BasePoint) (hy : y.physical) (hm : 0 < y.1.m) (hu : 0 ≤ y.u) (t : ℝ) :
    (move (y,t)).physical := by
  change y.χ/logistic y.χ t = y.1.m/(y.1.m+y.u*Real.exp t)
  rw [hy,logistic]
  have h₁ := Real.exp_pos t
  have h₂ : 0 < y.1.m+y.u := by positivity
  have h₃ : 0 < y.1.m+y.u*Real.exp t := by positivity
  have hd : y.1.m/(y.1.m+y.u)+(1-y.1.m/(y.1.m+y.u))*Real.exp t =
      (y.1.m+y.u*Real.exp t)/(y.1.m+y.u) := by field_simp; ring
  rw [hd]
  field_simp

end CrossZero.Horizontal
