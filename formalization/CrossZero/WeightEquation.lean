module

public import CrossZero.Attenuation
public import CrossZero.ScalarMaximum

@[expose] public section

/-! The transport solution, restricted to the physical surface,
solves an ordinary scalar linear equation. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Horizontal
open Fiber

variable {n N : ℕ} {K : Set BasePoint} {b : Chart K n} {c u : ℝ} {p : Settings}

namespace Weight
variable (w : Weight b N)

def restricted (c : ℝ) (p : Settings) (u : ℝ) := w.B (c,ray p u)
def product (c : ℝ) (p : Settings) (u : ℝ) := u^N*w.restricted c p u

def Equation (c : ℝ) := ∀ y ∈ K,
  b.pi (c,y)*dz w.B (c,y) = b.gap N (c,y)*w.B (c,y)-ramp (c,y)

lemma positive_at_two (c : ℝ) (p : Settings) : 0 < w.product c p 2 := by
  have hh := (abs_le.mp (w.close (c,ray p 2))).1
  rw [ramp,ray_u,Real.smoothTransition.one_of_one_le (by norm_num)] at hh
  exact mul_pos (by positivity) (show 0 < w.B (c,ray p 2) by linarith)

lemma restricted_deriv (c : ℝ) (hm : 0 ≤ p.m) (hu : 0 < u) :
    HasDerivAt (w.restricted c p) (u⁻¹*dz w.B (c,ray p u)) u := by
  have hn : ((n+2:ℕ) : ℕ∞ω) ≠ 0 := by exact_mod_cast (show n+2 ≠ 0 by omega)
  have hh := ((w.smooth.differentiable hn) (c,ray p u)).hasFDerivAt.comp_hasDerivAt u
    ((hasDerivAt_const _ c).prodMk (ray_jet hm hu))
  rw [show ((0:ℝ),u⁻¹ • Z (ray p u)) = u⁻¹ • ((0:ℝ),Z (ray p u)) by simp,
    map_smul,smul_eq_mul] at hh
  exact hh

lemma restrict_c (c : ℝ) (hm : 0 < p.m) (hu : 0 ≤ u) :
    ContinuousAt (w.restricted c p) u :=
  w.smooth.continuous.continuousAt.comp (f := fun t => (c,ray p t))
    (continuousAt_const.prodMk (continuousAt_const.prodMk
      (continuousAt_id.prodMk (continuousAt_const.div (continuousAt_const.add continuousAt_id)
        (add_pos_of_pos_of_nonneg hm hu).ne'))))

lemma zero (he : w.Equation c) (hm : 0 < p.m)
    (hy : ray p 0 ∈ K) (hd : 0 < b.decay (c,ray p 0)) :
    w.product c p 0 = 0 := by
  have hz : Z (ray p 0) = 0 := by simp [Z,ray,BasePoint.u,BasePoint.χ,hm.ne',Prod.ext_iff]
  have h0 := he _ hy
  simp only [dz,hz,show ((0:ℝ),(0:BasePoint)) = 0 from rfl,map_zero,mul_zero,
    ramp,ray_u,Real.smoothTransition.zero_of_nonpos (by norm_num : (0:ℝ)-1 ≤ 0),
    _root_.sub_zero] at h0
  cases N with
  | zero =>
    simp only [Chart.gap,Nat.cast_zero,zero_mul,_root_.sub_zero] at h0
    exact mul_eq_zero_of_right _ ((mul_eq_zero.mp h0.symm).resolve_left hd.ne')
  | succ k => simp [product]

lemma equation (he : w.Equation c) (hm : 0 ≤ p.m) (hu : 0 < u) (hy : ray p u ∈ K) :
    ∃ a, HasDerivAt (w.product c p) a u ∧ b.heightSpeed c p u*a =
      b.decay (c,ray p u)*w.product c p u - u^N*Real.smoothTransition (u-1) := by
  have hd := ((hasDerivAt_id' u).pow N).mul (w.restricted_deriv c hm hu)
  refine ⟨_,hd,?_⟩
  have hh := he _ hy
  have hp : (N:ℝ)*u^(N-1)*u = N*u^N := by
    cases N with
    | zero => simp
    | succ k => simp [pow_succ,mul_assoc]
  dsimp only [product,restricted,Chart.heightSpeed,Chart.gap,ramp,ray_u] at hh ⊢
  simp only [Pi.pow_apply]
  have hz := hu.ne'
  field_simp
  linear_combination u^N*hh + b.pi (c,ray p u)*w.B (c,ray p u)*hp

end Weight
end CrossZero.Horizontal
