module

public import CrossZero.LargeDifference

@[expose] public section

/-! A test at an arbitrary fixed positive position t in the
coefficient scale. This coordinate does not require t/m bounded. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Horizontal
variable {n : ℕ} {K : Set BasePoint} {c r t y : ℝ} {p : Settings}

def testPoint (x : Zoom) : BasePoint :=
  (x.2.1.stretch x.1,x.1*x.2.2,x.2.1.m/(x.2.1.m+x.2.2))

lemma test_eq (p : Settings) (hr : 0 < r) (t : ℝ) :
    testPoint (r,p,t) = ray (p.stretch r) (r*t) := by
  simp only [testPoint,ray,Settings.stretch_m,← mul_add,mul_div_mul_left _ _ hr.ne']

@[fun_prop] lemma stretch_c {s : ℕ∞ω} :
    ContDiff ℝ s (fun x : ℝ × Settings => x.2.stretch x.1) := by
  unfold Settings.stretch Settings.m Settings.a Settings.k Settings.b Settings.g Settings.δ
  fun_prop

lemma test_c {s : ℕ∞ω} (r : ℝ) (hp : p.m+t ≠ 0) :
    ContDiffAt ℝ s testPoint (r,p,t) := by
  have hz := (zoom_c (s := s)).contDiffAt (x := (r,p,t))
  exact hz.fst.prodMk ((contDiffAt_fst.mul contDiffAt_snd.snd).prodMk
    (contDiffAt_snd.fst.fst.fst.div (contDiffAt_snd.fst.fst.fst.add contDiffAt_snd.snd) hp))

lemma quadratic_c {s : ℕ∞ω} : ContDiff ℝ s (fun x : Foot => quadratic x.1 x.2) := by
  unfold quadratic Settings.b Settings.g
  fun_prop

namespace Chart
variable (b : Chart K n)

def test (c : ℝ) (x : Zoom) :=
  let p := x.2.1
  let t := x.2.2
  quadratic p t + c*x.1*p.δ*t^2*(p.m+t)*piFactor b.A (c,testPoint x)

@[simp] lemma test_zero (c : ℝ) (p : Settings) (t : ℝ) : b.test c (0,p,t) = quadratic p t :=
  by simp [test]

lemma test_smooth (c r : ℝ) (hp : p.m+t ≠ 0) :
    ContDiffAt ℝ (n+3:ℕ) (b.test c) (r,p,t) := by
  have hh := (piFactor_c b.coefficients.smooth).contDiffAt.comp (r,p,t)
    (f := fun x => (c,testPoint x)) (contDiffAt_const.prodMk (test_c r hp))
  unfold test
  dsimp only
  unfold quadratic Settings.m Settings.δ Settings.g Settings.b
  fun_prop

lemma test_pi (c : ℝ) (hr : 0 < r) (hp : p.m+t ≠ 0) :
    b.pi (c,ray (p.stretch r) (r*t)) = (c*r)^2*b.test c (r,p,t) := by
  have hs : (p.stretch r).m+r*t ≠ 0 := by
    rw [Settings.stretch_m,← mul_add]
    exact mul_ne_zero hr.ne' hp
  rw [pi,pi_factor b.A c (ray_physical (p.stretch r) (r*t)) hs,test,test_eq p hr]
  simp only [polynomial,quadratic,ray,BasePoint.u,Settings.stretch_m,Settings.stretch_b,
    Settings.stretch_g,Settings.stretch_drift]
  ring

def OpenPath (c : ℝ) (x : Zoom) :=
  0 < x.1 ∧ 0 < x.2.1.m ∧ 0 < x.2.2 ∧
    allowed b c (zoom x).1 (largeEntry x) 1

lemma open_test (h : b.OpenPath c (r,p,y)) (ht : p.m*y ≤ t) (hu : r*t ≤ 1) :
    0 < b.test c (r,p,t) := by
  obtain ⟨hr,hm,hy,ha⟩ := h
  have ht' := (mul_pos hm hy).trans_le ht
  have hh : 0 < b.heightSpeed c (p.stretch r) (r*t) :=
    ha _ ⟨mul_le_mul_of_nonneg_left ht hr.le,hu⟩
  rw [heightSpeed,b.test_pi c hr (add_pos hm ht').ne'] at hh
  exact pos_of_mul_pos_right (pos_of_mul_pos_right hh (mul_pos hr ht').le) (sq_nonneg _)

end Chart
end CrossZero.Horizontal
