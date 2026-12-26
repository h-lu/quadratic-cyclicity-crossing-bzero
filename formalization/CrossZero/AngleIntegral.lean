module

public import CrossZero.LargeTheorem
public import CrossZero.ReflectFlight

@[expose] public section

/-! Closed form of the large-scale difference. The two arctangent
endpoint arguments are positive reciprocals. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Horizontal
variable {p q : Settings} {s d b : ℝ}

def Settings.flip (p : Settings) : Settings :=
  ((p.m,-p.a),(p.k,-p.b),(p.g,-p.δ))

@[simp] lemma Settings.flip_m (p : Settings) : p.flip.m = p.m := rfl
@[simp] lemma Settings.flip_b (p : Settings) : p.flip.b = -p.b := rfl
@[simp] lemma Settings.flip_g (p : Settings) : p.flip.g = p.g := rfl
@[simp] lemma Settings.flip_δ (p : Settings) : p.flip.δ = -p.δ := rfl
@[simp] lemma Settings.flip_a (p : Settings) : p.flip.a = -p.a := rfl
@[simp] lemma Settings.flip_k (p : Settings) : p.flip.k = p.k := rfl

@[fun_prop] lemma Settings.flip_c {n : ℕ∞ω} : ContDiff ℝ n Settings.flip := by
  unfold Settings.flip Settings.m Settings.a Settings.k Settings.b Settings.g Settings.δ
  fun_prop

lemma Settings.flip_actual (p : Settings) (c : ℝ) :
    p.flip.actual c = Saddle.rev (p.actual c) := by
  simp [actual,Saddle.rev,Params.B,Params.k,Params.α,Params.b,Params.δ]

def angular (b : ℝ) := Real.pi*b/Real.sqrt (4-b^2)

lemma gap_pos (hb : |b| < 2) : 0 < 4-b^2 := by
  nlinarith [sq_abs b,abs_nonneg b]

lemma arc_primitive (hg : p.g = 1) (hb : |p.b| < 2) (hd : 0 < d) (hd' : d^2=4-p.b^2)
    (t : ℝ) :
    HasDerivAt (fun u => 2*p.b/d * Real.arctan ((2*u-p.b)/d)) (arcRate p t) t := by
  have hh := (((((hasDerivAt_id' t).const_mul 2).sub_const p.b).div_const d).arctan).const_mul
    (2*p.b/d)
  refine hh.congr_deriv ?_
  have hq : 0 < dual p t := by rw [self_dual p hg];exact unrestricted_pos hg hb t
  have he : 1+((2*t-p.b)/d)^2 = 4*dual p t/d^2 := by
    rw [dual,hg]
    field_simp
    linarith
  rw [he,arcRate]
  field_simp
  ring

lemma angle_formula (hg : p.g = 1) (hb : |p.b| < 2) (hd : 0 < d) (hd' : d^2=4-p.b^2) :
    angle p = 2*p.b/d * (Real.arctan ((2-p.b)/d)+Real.arctan (p.b/d)) := by
  rw [angle,arc,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun u => 2*p.b/d * Real.arctan ((2*u-p.b)/d))
    (fun t _ => arc_primitive hg hb hd hd' t) ((dual_c hg hb).1.intervalIntegrable _ _)]
  rw [mul_one,mul_zero,zero_sub,neg_div,Real.arctan_neg]
  ring

lemma angle_sub (hg : p.g = 1) (hb : |p.b| < 2) (hg' : q.g = 1) (he : q.b = -p.b) :
    angle p-angle q = angular p.b := by
  let d := Real.sqrt (4-p.b^2)
  have hd : 0 < d := Real.sqrt_pos_of_pos (gap_pos hb)
  have hd' : d^2 = 4-p.b^2 := Real.sq_sqrt (gap_pos hb).le
  have hb' : |q.b| < 2 := by rw [he,abs_neg];exact hb
  have hx : 0 < 2-p.b := sub_pos.mpr ((le_abs_self _).trans_lt hb)
  have hi : (2- -p.b)/d = ((2-p.b)/d)⁻¹ := by
    rw [inv_div]
    field_simp
    linarith
  rw [angle_formula hg hb hd hd',
    angle_formula hg' hb' hd (by rw [he,neg_sq,hd']),he,hi,
    Real.arctan_inv_of_pos (div_pos hx hd),neg_div,Real.arctan_neg]
  change _ = Real.pi*p.b/d
  ring

lemma angular_derivative : HasDerivAt angular (Real.pi/2) 0 := by
  have h := ((hasDerivAt_id' (0:ℝ)).const_mul Real.pi).div
    ((((hasDerivAt_id' (0:ℝ)).pow 2).const_sub 4).sqrt (by norm_num)) (by norm_num)
  refine h.congr_deriv ?_
  norm_num
  ring

end CrossZero.Horizontal
