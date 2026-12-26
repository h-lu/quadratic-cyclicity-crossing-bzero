module

public import CrossZero.RadiusChart

@[expose] public section

/-! Differential of the affine normalization at the crossing. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Radius

def linear (u : QuadField) : QuadField :=
  ⟨u.p02-u.p00, u.p10+u.p11-u.q20-u.q02, 2*u.p02-u.p01-2*u.q11,
    u.p20, u.p11-u.q02, u.p02, u.q01+u.q00, u.p01+2*u.q10+u.p00,
    u.q20+u.q02+u.q01, u.q20, u.p01+2*u.q10+u.q11, u.q02⟩

private lemma line (c : ℝ) : HasDerivAt (fun t : ℝ => t*c) c 0 := by
  simpa using (hasDerivAt_id' (0 : ℝ)).mul_const c

set_option maxHeartbeats 800000 in
private lemma linear_eval (u : QuadField) (z : Plane) :
    HasDerivAt (fun t : ℝ => (build (t • u)).eval z) ((linear u).eval z) 0 := by
  have ha := (line u.q10).const_add 1
  have hn := (line u.q11).const_add 1
  have hs := (line u.p01).const_add 1
  have hx := ((ha.mul_const z.1).add ((line u.q02).mul_const z.2)).add (line u.q01)
  have hy := (((line u.q20).mul_const z.1).add (hn.mul_const z.2)).add (line u.p00)
  have hq := hy.const_add 1
  have hP := ((((hq.neg.const_add 1).sub ((line u.p02).neg.mul (hq.pow 2))).add
    (((line u.p10).add ((line u.p11).mul hq)).mul hx)).add ((line u.p20).mul (hx.pow 2)))
  have hR := (hx.mul hq).add (line u.q00)
  have he := (hs.mul ((hn.mul hP).sub ((line u.q02).mul hR))).prodMk
    (hs.mul ((ha.mul hR).sub ((line u.q20).mul hP)))
  simp only [build_eval, Params.field, Y_eval, sub_eq_add_neg]
  refine he.congr_deriv ?_
  ext <;> simp [linear, QuadField.eval] <;> ring

lemma differential (u : QuadField) : fderiv ℝ build 0 u = linear u := by
  apply QuadField.ext_of_eval_eq
  intro z
  have hc := ((contDiff_build (j := 1)).differentiable one_ne_zero).differentiableAt
    (x := (0 : ℝ) • u)
  have hu : HasDerivAt (fun t : ℝ => t • u) u 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).smul_const u
  have h := (QuadField.evalAt z).hasFDerivAt.comp_hasDerivAt 0
    (hc.hasFDerivAt.comp_hasDerivAt 0 hu)
  simpa using h.unique (linear_eval u z)

lemma trivial_kernel (u : QuadField) (hu : fderiv ℝ build 0 u = 0) : u = 0 := by
  rw [differential] at hu
  have hp00 := congrArg QuadField.p00 hu
  have hp10 := congrArg QuadField.p10 hu
  have hp01 := congrArg QuadField.p01 hu
  have hp20 := congrArg QuadField.p20 hu
  have hp11 := congrArg QuadField.p11 hu
  have hp02 := congrArg QuadField.p02 hu
  have hq00 := congrArg QuadField.q00 hu
  have hq10 := congrArg QuadField.q10 hu
  have hq01 := congrArg QuadField.q01 hu
  have hq20 := congrArg QuadField.q20 hu
  have hq11 := congrArg QuadField.q11 hu
  have hq02 := congrArg QuadField.q02 hu
  simp only [linear, QuadField.zero_p00,
    QuadField.zero_p10,
    QuadField.zero_p01,
    QuadField.zero_p20,
    QuadField.zero_p11,
    QuadField.zero_p02,
    QuadField.zero_q00,
    QuadField.zero_q10,
    QuadField.zero_q01,
    QuadField.zero_q20,
    QuadField.zero_q11,
    QuadField.zero_q02] at *
  ext <;> simp <;> linarith

end CrossZero.Radius
