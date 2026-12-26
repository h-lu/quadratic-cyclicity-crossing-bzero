module

public import CrossZero.UpperPair
public import CrossZero.RamifiedLaw

@[expose] public section

/-! The finite upper saddle in scaled coordinates. Write the
negative vertical velocity divided by Y as v, so v vanishes at the
true turn. The signed distance from the moving saddle height is y. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Peak
open Horizontal
variable {p : Settings} {a c Y : ℝ}

def d (c : ℝ) (p : Settings) := (c*p.m)^3*p.δ
def b (c : ℝ) (p : Settings) := (c*p.m)*c*p.b
def B (c : ℝ) (p : Settings) := c^2*p.g
def n (c : ℝ) (p : Settings) := p.a*d c p-(c*p.m)^2

def rest (c : ℝ) (p : Settings) (Y : ℝ) :=
  1+p.k*Y+n c p/Y+b c p*d c p/Y^2-B c p*d c p^2/Y^3

def drag (c : ℝ) (p : Settings) (Y : ℝ) :=
  p.a+b c p/Y-(1+2*B c p)*d c p/Y^2

def bend (c : ℝ) (p : Settings) (Y : ℝ) := -B c p/Y

def slope (c : ℝ) (p : Settings) (E Y : ℝ) :=
  -p.k + n c p/(E*Y) + b c p*d c p*(E+Y)/(E^2*Y^2)
    - B c p*d c p^2*(E^2+E*Y+Y^2)/(E^3*Y^3)

def ref (a : ℝ) := atLimit a (-1)

@[simp] lemma flip_ref (a : ℝ) : (ref a).flip = ref (-a) := by
  simp [ref,atLimit,Settings.flip,Settings.m,Settings.a,Settings.k,Settings.b,Settings.g,Settings.δ]

@[simp] lemma rest_flip (c : ℝ) (p : Settings) (Y : ℝ) : rest c p.flip Y = rest c p Y := by
  simp [rest,n,d,b,B]

@[simp] lemma drag_flip (c : ℝ) (p : Settings) (Y : ℝ) : drag c p.flip Y = -drag c p Y := by
  simp [drag,d,b,B]
  ring

@[simp] lemma slope_flip (c : ℝ) (p : Settings) (E Y : ℝ) : slope c p.flip E Y = slope c p E Y := by
  simp [slope,n,d,b,B]

@[simp] lemma rest_ref (a c Y : ℝ) : rest c (ref a) Y = 1-Y := by
  simp [rest,ref,atLimit,n,d,b,B,Settings.k,Settings.m,sub_eq_add_neg]

@[simp] lemma slope_ref (a c E Y : ℝ) : slope c (ref a) E Y = 1 := by
  simp [slope,ref,atLimit,n,d,b,B,Settings.k,Settings.m]

@[simp] lemma drag_ref (a c Y : ℝ) : drag c (ref a) Y = a := by
  simp [drag,ref,atLimit,b,d,B,Settings.m,Settings.a]

@[simp] lemma bend_ref (a c Y : ℝ) : bend c (ref a) Y = 0 := by
  simp [bend,B,ref,atLimit,Settings.g]

lemma slope_eq {E : ℝ} (he : 0 < E) (hy : 0 < Y) :
    rest c p Y = rest c p E+(E-Y)*slope c p E Y := by
  unfold rest slope
  field_simp
  ring

lemma rest_actual (hc : 0 < c) (hm : 0 < p.m) (hy : 0 < Y) :
    rest c p Y = -((c*p.m)^2/Y)*(p.actual c).Gq (Y/(c*p.m)^2) := by
  simp only [rest,n,b,d,B,Params.Gq,Settings.actual,G,Params.B,Params.α,Params.b,Params.k,Params.δ]
  field_simp
  ring

lemma rest_c {j : ℕ∞ω} (c : ℝ) (p : Settings) (hy : Y ≠ 0) :
    ContDiffAt ℝ j (fun x : Family => rest c x.1 x.2) (p,Y) := by
  unfold rest n d b B Settings.k Settings.a Settings.m Settings.g Settings.b Settings.δ
  fun_prop (disch := first | exact hy | exact pow_ne_zero _ hy)

end CrossZero.UpperArc.Peak
