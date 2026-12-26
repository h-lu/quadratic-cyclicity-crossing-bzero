module

public import CrossZero.RadiusCoord

@[expose] public section

/-! A twelve-dimensional chart with the affine matrix and the time factor
as explicit coordinates.  The quadratic-field norm always refers to
the original coefficients, including after this change of coordinates. -/

noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Radius

def par (u : QuadField) : Params := (u.p20,-u.p02,u.p11,u.p10,u.q00)

def a (u : QuadField) := 1 + u.q10
def n (u : QuadField) := 1 + u.q11
def s (u : QuadField) := 1 + u.p01

def changePoint (u : QuadField) (z : Plane) : Plane :=
  (a u * z.1 + u.q02 * z.2 + u.q01, u.q20 * z.1 + n u * z.2 + u.p00)

def adj (u : QuadField) (z : Plane) : Plane :=
  (n u * z.1 - u.q02 * z.2, a u * z.2 - u.q20 * z.1)

def determinant (u : QuadField) := a u * n u - u.q02 * u.q20

def view (u : QuadField) : QuadField :=
  let c := 1 + u.p00
  let w := u.q01
  let m := u.q20
  let v := u.q02
  ⟨-u.p00 + u.p02*c^2 + u.p10*w + u.p11*w*c + u.p20*w^2,
   -m + 2*u.p02*m*c + u.p10*a u + u.p11*(a u*c+m*w) + 2*u.p20*a u*w,
   -n u + 2*u.p02*n u*c + u.p10*v + u.p11*(v*c+n u*w) + 2*u.p20*v*w,
   u.p02*m^2 + u.p11*a u*m + u.p20*a u^2,
   2*u.p02*m*n u + u.p11*(a u*n u+m*v) + 2*u.p20*a u*v,
   u.p02*n u^2 + u.p11*v*n u + u.p20*v^2,
   w*c + u.q00, a u*c+w*m, v*c+w*n u, a u*m, a u*n u+v*m, v*n u⟩

def post (u X : QuadField) : QuadField :=
  ⟨n u * X.p00 - u.q02 * X.q00,
   n u * X.p10 - u.q02 * X.q10,
   n u * X.p01 - u.q02 * X.q01,
   n u * X.p20 - u.q02 * X.q20,
   n u * X.p11 - u.q02 * X.q11,
   n u * X.p02 - u.q02 * X.q02,
   a u * X.q00 - u.q20 * X.p00,
   a u * X.q10 - u.q20 * X.p10,
   a u * X.q01 - u.q20 * X.p01,
   a u * X.q20 - u.q20 * X.p20,
   a u * X.q11 - u.q20 * X.p11,
   a u * X.q02 - u.q20 * X.p02⟩

def build (u : QuadField) := s u • post u (view u)

@[fun_prop] lemma contDiff_par {j : ℕ∞ω} : ContDiff ℝ j par := by unfold par; fun_prop
@[fun_prop] lemma continuous_par : Continuous par := (contDiff_par (j := ω)).continuous

@[simp] lemma par_zero : par 0 = 0 := by simp [par]

private lemma view_eval (u : QuadField) (z : Plane) :
    (view u).eval z = (par u).field.eval (changePoint u z) := by
  rw [Params.field,Y_eval]
  ext <;> simp only [view, QuadField.eval, par, Params.B, Params.k, Params.α, Params.b,
    Params.δ, q, changePoint] <;> ring

private lemma post_eval (u X : QuadField) (z : Plane) :
    (post u X).eval z = adj u (X.eval z) := by
  ext <;> simp only [post, QuadField.eval, adj] <;> ring

lemma build_eval (u : QuadField) (z : Plane) :
    (build u).eval z = s u • adj u ((par u).field.eval (changePoint u z)) := by
  change QuadField.evalAt z (s u • post u (view u)) = _
  rw [map_smul, QuadField.evalAt_apply, post_eval, view_eval]

@[simp] lemma build_zero : build 0 = X_B 0 := by
  apply QuadField.ext_of_eval_eq
  intro z
  simp [build_eval, s, adj, a, n, changePoint]

set_option maxHeartbeats 800000 in
private lemma contDiff_view {j : ℕ∞ω} : ContDiff ℝ j view := by
  rw [QuadField.contDiff_iff]
  simp only [view, a, n]
  repeat' apply And.intro
  all_goals fun_prop

private lemma contDiff_post {j : ℕ∞ω} :
    ContDiff ℝ j (fun x : QuadField × QuadField => post x.1 x.2) := by
  rw [QuadField.contDiff_iff]
  simp only [post, a, n]
  repeat' apply And.intro
  all_goals fun_prop

@[fun_prop] lemma contDiff_build {j : ℕ∞ω} : ContDiff ℝ j build :=
  (show ContDiff ℝ j s by unfold s; fun_prop).smul
    (contDiff_post.comp (contDiff_id.prodMk contDiff_view))

@[fun_prop] lemma continuous_build : Continuous build := (contDiff_build (j := ω)).continuous

/-- Reversal of time combined with reflection in the y axis. -/
def reflect (X : QuadField) : QuadField :=
  ⟨X.p00, -X.p10, X.p01, X.p20, -X.p11, X.p02, -X.q00, X.q10, -X.q01, -X.q20, X.q11, -X.q02⟩

@[fun_prop] lemma contDiff_reflect {j : ℕ∞ω} : ContDiff ℝ j reflect := by
  rw [QuadField.contDiff_iff]
  simp only [reflect]
  repeat' apply And.intro
  all_goals fun_prop

@[fun_prop] lemma continuous_reflect : Continuous reflect := (contDiff_reflect (j := ω)).continuous

@[simp] lemma reflect_base (B : ℝ) : reflect (X_B B) = X_B B := by simp [reflect,X_B]

@[simp] lemma reflect_zero : reflect 0 = 0 := by simp [reflect]; rfl

lemma reflect_build (u : QuadField) : reflect (build u) = build (reflect u) := by
  ext <;> simp only [build, s, post, view, n, a, reflect, QuadField.smul_p00, QuadField.smul_p10, QuadField.smul_p01, QuadField.smul_p20, QuadField.smul_p11, QuadField.smul_p02, QuadField.smul_q00, QuadField.smul_q10, QuadField.smul_q01, QuadField.smul_q20, QuadField.smul_q11, QuadField.smul_q02] <;> ring

end CrossZero.Radius
