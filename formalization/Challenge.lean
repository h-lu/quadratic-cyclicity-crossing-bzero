module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Six local theorems at the boundary of the quadratic center family

All objects below are specified independently of the proof libraries.
The six numbered assertions are those of the 56-page manuscript.
Two orbit and passage statements make nesting and the choice of turning
coordinate explicit. Two local inverse statements specify the analytic
branches in Theorem 25. All ten proof slots are compared.

The field coefficients are ordered by 1, x, y, x², xy, y² in each component.
The induced norm is Euclidean. Distances between sets use the spherical
metric on the closed upper hemisphere. Counting uses containment alone.
-/

@[expose] public section
noncomputable section
open Filter Topology Set Metric
open scoped RealInnerProductSpace ContDiff
namespace CrossZero

/-- 2D determinant of two planar vectors `u, v : ℝ × ℝ`. -/
def det2 (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1
/-- The space `𝒬 = ℝ¹²` of real planar quadratic vector fields of degree at most two. -/
@[ext]
structure QuadField where
  p00 : ℝ
  p10 : ℝ
  p01 : ℝ
  p20 : ℝ
  p11 : ℝ
  p02 : ℝ
  q00 : ℝ
  q10 : ℝ
  q01 : ℝ
  q20 : ℝ
  q11 : ℝ
  q02 : ℝ

namespace QuadField

instance : Zero QuadField where
  zero := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

instance : Add QuadField where
  add X Y := ⟨X.p00 + Y.p00, X.p10 + Y.p10, X.p01 + Y.p01, X.p20 + Y.p20, X.p11 + Y.p11, X.p02 + Y.p02,
    X.q00 + Y.q00, X.q10 + Y.q10, X.q01 + Y.q01, X.q20 + Y.q20, X.q11 + Y.q11, X.q02 + Y.q02⟩

instance : Neg QuadField where
  neg X := ⟨-X.p00, -X.p10, -X.p01, -X.p20, -X.p11, -X.p02,
    -X.q00, -X.q10, -X.q01, -X.q20, -X.q11, -X.q02⟩

instance : Sub QuadField where
  sub X Y := ⟨X.p00 - Y.p00, X.p10 - Y.p10, X.p01 - Y.p01, X.p20 - Y.p20, X.p11 - Y.p11, X.p02 - Y.p02,
    X.q00 - Y.q00, X.q10 - Y.q10, X.q01 - Y.q01, X.q20 - Y.q20, X.q11 - Y.q11, X.q02 - Y.q02⟩

instance : SMul ℝ QuadField where
  smul c X := ⟨c * X.p00, c * X.p10, c * X.p01, c * X.p20, c * X.p11, c * X.p02,
    c * X.q00, c * X.q10, c * X.q01, c * X.q20, c * X.q11, c * X.q02⟩

instance : AddCommGroup QuadField where
  add_assoc a b c := by ext <;> exact add_assoc _ _ _
  zero_add a := by ext <;> exact zero_add _
  add_zero a := by ext <;> exact add_zero _
  neg_add_cancel a := by ext <;> exact neg_add_cancel _
  add_comm a b := by ext <;> exact add_comm _ _
  sub_eq_add_neg a b := by ext <;> exact sub_eq_add_neg _ _
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module ℝ QuadField where
  one_smul a := by ext <;> exact one_mul _
  mul_smul r s a := by ext <;> exact mul_assoc _ _ _
  smul_zero r := by ext <;> exact mul_zero _
  smul_add r a b := by ext <;> exact mul_add _ _ _
  add_smul r s a := by ext <;> exact add_mul _ _ _
  zero_smul a := by ext <;> exact zero_mul _

/-- Linear equivalence between `QuadField` and `Fin 12 → ℝ`. -/
def toFin : QuadField ≃ₗ[ℝ] (Fin 12 → ℝ) where
  toFun X := ![X.p00, X.p10, X.p01, X.p20, X.p11, X.p02,
    X.q00, X.q10, X.q01, X.q20, X.q11, X.q02]
  invFun v := ⟨v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9, v 10, v 11⟩
  left_inv X := by cases X; rfl
  right_inv v := by
    ext i
    fin_cases i <;> rfl
  map_add' X Y := by
    ext i
    fin_cases i <;> rfl
  map_smul' c X := by
    ext i
    fin_cases i <;> rfl

/-- Linear equivalence between `QuadField` and `EuclideanSpace ℝ (Fin 12)`. -/
def toEuclid : QuadField ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 12) :=
  toFin.trans (WithLp.linearEquiv 2 ℝ (Fin 12 → ℝ)).symm

instance : NormedAddCommGroup QuadField :=
  NormedAddCommGroup.induced QuadField (EuclideanSpace ℝ (Fin 12))
    toEuclid.toAddMonoidHom toEuclid.injective

instance : NormedSpace ℝ QuadField :=
  NormedSpace.induced ℝ QuadField (EuclideanSpace ℝ (Fin 12)) toEuclid.toLinearMap

/-- Evaluation of a quadratic vector field at `(x, y) : ℝ × ℝ`. -/
def eval (X : QuadField) (p : ℝ × ℝ) : ℝ × ℝ :=
  (X.p00 + X.p10 * p.1 + X.p01 * p.2 + X.p20 * p.1 ^ 2 + X.p11 * p.1 * p.2 + X.p02 * p.2 ^ 2,
   X.q00 + X.q10 * p.1 + X.q01 * p.2 + X.q20 * p.1 ^ 2 + X.q11 * p.1 * p.2 + X.q02 * p.2 ^ 2)

/-- Jacobian matrix of `X` at `p = (x, y)`. -/
def jacobian (X : QuadField) (p : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![X.p10 + 2 * X.p20 * p.1 + X.p11 * p.2, X.p01 + X.p11 * p.1 + 2 * X.p02 * p.2;
     X.q10 + 2 * X.q20 * p.1 + X.q11 * p.2, X.q01 + X.q11 * p.1 + 2 * X.q02 * p.2]

end QuadField

/-- `Γ` is a periodic orbit (non-equilibrium closed trajectory) of `X`. -/
def IsPeriodicOrbit (X : QuadField) (Γ : Set (ℝ × ℝ)) : Prop :=
  ∃ γ : ℝ → ℝ × ℝ, ∃ T > 0,
    (∀ t, HasDerivAt γ (X.eval (γ t)) t) ∧
    (∀ t, γ (t + T) = γ t) ∧
    Γ = Set.range γ ∧
    (∃ t, γ t ≠ γ 0)

/-- `T₀ > 0` is the minimal positive period of a parametrization `γ` of `Γ`. -/
def IsMinimalPeriodParam (X : QuadField) (Γ : Set (ℝ × ℝ)) (γ : ℝ → ℝ × ℝ) (T₀ : ℝ) : Prop :=
  0 < T₀ ∧
  (∀ t, HasDerivAt γ (X.eval (γ t)) t) ∧
  (∀ t, γ (t + T₀) = γ t) ∧
  Γ = Set.range γ ∧
  (∃ t, γ t ≠ γ 0) ∧
  (∀ T > 0, (∀ t, γ (t + T) = γ t) → T₀ ≤ T)

/-- `Γ` is a limit cycle (an isolated periodic orbit) of `X`. -/
def IsLimitCycle (X : QuadField) (Γ : Set (ℝ × ℝ)) : Prop :=
  IsPeriodicOrbit X Γ ∧ ∃ W ∈ 𝓝ˢ Γ, ∀ Γ', IsPeriodicOrbit X Γ' → Γ' ⊆ W → Γ' = Γ

/-- `P` is a smooth first-return map for `Γ` on a transverse section `p₀ + s • n`. -/
def IsFirstReturnMap (X : QuadField) (Γ : Set (ℝ × ℝ)) (p₀ n : ℝ × ℝ) (T₀ : ℝ)
    (P τ : ℝ → ℝ) (δ : ℝ) : Prop :=
  p₀ ∈ Γ ∧
  (∃ γ, γ 0 = p₀ ∧ IsMinimalPeriodParam X Γ γ T₀) ∧
  det2 (X.eval p₀) n ≠ 0 ∧
  0 < δ ∧
  ContDiffOn ℝ (⊤ : ℕ∞) P (Set.Ioo (-δ) δ) ∧
  ContDiffOn ℝ (⊤ : ℕ∞) τ (Set.Ioo (-δ) δ) ∧
  P 0 = 0 ∧
  τ 0 = T₀ ∧
  ∀ s ∈ Set.Ioo (-δ) δ, ∃ γ : ℝ → ℝ × ℝ,
    (∀ t ∈ Set.Icc 0 (τ s), HasDerivAt γ (X.eval (γ t)) t) ∧
    γ 0 = p₀ + s • n ∧
    γ (τ s) = p₀ + P s • n ∧
    0 < τ s ∧
    ∀ t ∈ Set.Ioo 0 (τ s), γ t ∉ (fun u => p₀ + u • n) '' Set.Ioo (-δ) δ

/-- Order of the zero of `P(s) - s` at `s = 0` in `ℕ∞` (returning `⊤` if all derivatives vanish). -/
def returnMultiplicity (P : ℝ → ℝ) : ℕ∞ :=
  sInf { m : ℕ∞ | ∃ n : ℕ, (n : ℕ∞) = m ∧ iteratedDeriv n (fun s => P s - s) 0 ≠ 0 }

/-- Floquet multiplier `P'(0)` of a periodic orbit `Γ` (well-definedness independent of section
is proved in `Poincare.lean`). -/
def floquetMultiplier (X : QuadField) (Γ : Set (ℝ × ℝ)) : ℝ :=
  Classical.epsilon fun μ : ℝ =>
    ∃ p₀ n T₀ P τ δ, IsFirstReturnMap X Γ p₀ n T₀ P τ δ ∧ μ = deriv P 0

/-- Multiplicity of a limit cycle `Γ` as the order of the zero of `P(s) - s` at `0`. -/
def limitCycleMultiplicity (X : QuadField) (Γ : Set (ℝ × ℝ)) : ℕ∞ :=
  sInf { m : ℕ∞ | ∃ p₀ n T₀ P τ δ, IsFirstReturnMap X Γ p₀ n T₀ P τ δ ∧ m = returnMultiplicity P }

/-- Hyperbolicity: Floquet multiplier `≠ 1`. -/
def IsHyperbolic (X : QuadField) (Γ : Set (ℝ × ℝ)) : Prop :=
  floquetMultiplier X Γ ≠ 1

/-- Total limit cycle multiplicity of `X` restricted to orbits satisfying `P`. -/
def cycleMultiplicityIn (X : QuadField) (P : Set (ℝ × ℝ) → Prop) : ℕ∞ :=
  ⨆ (s : Finset (Set (ℝ × ℝ))) (_ : ∀ Γ ∈ s, IsLimitCycle X Γ ∧ P Γ),
    ∑ Γ ∈ s, limitCycleMultiplicity X Γ

/-! ## Great-circle distance and the boundary sets -/

/-- Three-dimensional Euclidean space `ℝ³`. -/
abbrev Vec3 := EuclideanSpace ℝ (Fin 3)

/-- Construct a `Vec3` from three real coordinates. -/
def vec3 (x y z : ℝ) : Vec3 := WithLp.toLp 2 ![x, y, z]

@[simp] lemma vec3_0 (x y z : ℝ) : vec3 x y z 0 = x := rfl
@[simp] lemma vec3_1 (x y z : ℝ) : vec3 x y z 1 = y := rfl
@[simp] lemma vec3_2 (x y z : ℝ) : vec3 x y z 2 = z := rfl

lemma norm_vec3_sq (x y z : ℝ) : ‖vec3 x y z‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_three, vec3_0, vec3_1, vec3_2, Real.norm_eq_abs, sq_abs]

lemma norm_vec3 (x y z : ℝ) : ‖vec3 x y z‖ = Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) := by
  rw [← norm_vec3_sq, Real.sqrt_sq (norm_nonneg _)]

/-- Closed upper hemisphere `S²_+ ⊆ ℝ³` serving as the Poincaré disc. -/
@[ext]
structure PoincareDisc where
  val : Vec3
  norm_eq : ‖val‖ = 1
  third_nonneg : 0 ≤ val 2

namespace PoincareDisc

lemma val_ne_zero (u : PoincareDisc) : u.val ≠ 0 := by
  intro h
  have := u.norm_eq
  rw [h, norm_zero] at this
  norm_num at this

/-- Great-circle distance in radians on `PoincareDisc`. -/
def greatCircleDist (u v : PoincareDisc) : ℝ :=
  InnerProductGeometry.angle u.val v.val

lemma greatCircleDist_eq_arccos (u v : PoincareDisc) :
    greatCircleDist u v = Real.arccos ⟪u.val, v.val⟫ := by
  simp [greatCircleDist, InnerProductGeometry.angle, u.norm_eq, v.norm_eq]

lemma greatCircleDist_self (u : PoincareDisc) : greatCircleDist u u = 0 :=
  InnerProductGeometry.angle_self u.val_ne_zero

lemma greatCircleDist_comm (u v : PoincareDisc) :
    greatCircleDist u v = greatCircleDist v u :=
  InnerProductGeometry.angle_comm u.val v.val

lemma greatCircleDist_nonneg (u v : PoincareDisc) : 0 ≤ greatCircleDist u v :=
  InnerProductGeometry.angle_nonneg u.val v.val

lemma greatCircleDist_le_pi (u v : PoincareDisc) : greatCircleDist u v ≤ Real.pi :=
  InnerProductGeometry.angle_le_pi u.val v.val

lemma greatCircleDist_eq_zero_iff (u v : PoincareDisc) :
    greatCircleDist u v = 0 ↔ u = v := by
  constructor
  · intro h
    obtain ⟨_, r, hr_pos, hr_eq⟩ := InnerProductGeometry.angle_eq_zero_iff.1 h
    have hn : ‖v.val‖ = r * ‖u.val‖ := by
      rw [hr_eq, norm_smul, Real.norm_of_nonneg hr_pos.le]
    rw [u.norm_eq, v.norm_eq, mul_one] at hn
    ext1
    rw [hr_eq, ← hn, one_smul]
  · rintro rfl
    exact greatCircleDist_self u

/-- Spherical triangle inequality for great-circle distance. -/
lemma greatCircleDist_triangle (u v w : PoincareDisc) :
    greatCircleDist u w ≤ greatCircleDist u v + greatCircleDist v w := by
  set a := greatCircleDist u v
  set b := greatCircleDist v w
  set c := greatCircleDist u w
  have ha0 : 0 ≤ a := greatCircleDist_nonneg u v
  have hb0 : 0 ≤ b := greatCircleDist_nonneg v w
  have hc0 : 0 ≤ c := greatCircleDist_nonneg u w
  have hcpi : c ≤ Real.pi := greatCircleDist_le_pi u w
  rcases le_total Real.pi (a + b) with hpi | hlt
  · exact hcpi.trans hpi
  · rw [← Real.strictAntiOn_cos.le_iff_ge (Set.mem_Icc.2 ⟨add_nonneg ha0 hb0, hlt⟩)
      (Set.mem_Icc.2 ⟨hc0, hcpi⟩)]
    rw [Real.cos_add]
    have hca : Real.cos a = ⟪u.val, v.val⟫ := by
      simpa [a, greatCircleDist, u.norm_eq, v.norm_eq] using
        InnerProductGeometry.cos_angle u.val v.val
    have hcb : Real.cos b = ⟪v.val, w.val⟫ := by
      simpa [b, greatCircleDist, v.norm_eq, w.norm_eq] using
        InnerProductGeometry.cos_angle v.val w.val
    have hcc : Real.cos c = ⟪u.val, w.val⟫ := by
      simpa [c, greatCircleDist, u.norm_eq, w.norm_eq] using
        InnerProductGeometry.cos_angle u.val w.val
    have hsa : 0 ≤ Real.sin a := InnerProductGeometry.sin_angle_nonneg u.val v.val
    have hsb : 0 ≤ Real.sin b := InnerProductGeometry.sin_angle_nonneg v.val w.val
    set u_perp := u.val - ⟪u.val, v.val⟫ • v.val
    set w_perp := w.val - ⟪w.val, v.val⟫ • v.val
    have huv : ⟪u.val, v.val⟫ = Real.cos a := hca.symm
    have hvu : ⟪v.val, u.val⟫ = Real.cos a := (real_inner_comm _ _).trans hca.symm
    have hvw : ⟪v.val, w.val⟫ = Real.cos b := hcb.symm
    have hwv : ⟪w.val, v.val⟫ = Real.cos b := (real_inner_comm _ _).trans hcb.symm
    have huw : ⟪u.val, w.val⟫ = Real.cos c := hcc.symm
    have hu_sq : ‖u_perp‖ ^ 2 = Real.sin a ^ 2 := by
      have hvv : ⟪v.val, v.val⟫ = 1 := by
        rw [real_inner_self_eq_norm_sq, v.norm_eq, one_pow]
      have huu : ⟪u.val, u.val⟫ = 1 := by
        rw [real_inner_self_eq_norm_sq, u.norm_eq, one_pow]
      rw [← real_inner_self_eq_norm_sq]
      simp only [u_perp, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        starRingEnd_apply, star_trivial, hvv, huu, huv, hvu]
      nlinarith [Real.sin_sq_add_cos_sq a]
    have hw_sq : ‖w_perp‖ ^ 2 = Real.sin b ^ 2 := by
      have hvv : ⟪v.val, v.val⟫ = 1 := by
        rw [real_inner_self_eq_norm_sq, v.norm_eq, one_pow]
      have hww : ⟪w.val, w.val⟫ = 1 := by
        rw [real_inner_self_eq_norm_sq, w.norm_eq, one_pow]
      rw [← real_inner_self_eq_norm_sq]
      simp only [w_perp, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        starRingEnd_apply, star_trivial, hvv, hww, hvw, hwv]
      nlinarith [Real.sin_sq_add_cos_sq b]
    have hu_norm : ‖u_perp‖ = Real.sin a := by
      have h1 := congrArg Real.sqrt hu_sq
      simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hsa] using h1
    have hw_norm : ‖w_perp‖ = Real.sin b := by
      have h1 := congrArg Real.sqrt hw_sq
      simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hsb] using h1
    have hcs : |⟪u_perp, w_perp⟫| ≤ Real.sin a * Real.sin b := by
      rw [← hu_norm, ← hw_norm]
      exact abs_real_inner_le_norm u_perp w_perp
    have hinner : ⟪u_perp, w_perp⟫ = Real.cos c - Real.cos a * Real.cos b := by
      have hvv : ⟪v.val, v.val⟫ = 1 := by
        rw [real_inner_self_eq_norm_sq, v.norm_eq, one_pow]
      simp only [u_perp, w_perp, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        starRingEnd_apply, star_trivial, hvv, huv, hvw, hwv, huw]
      ring
    rw [hinner] at hcs
    linarith [(abs_le.1 hcs).1]

instance : MetricSpace PoincareDisc where
  dist := greatCircleDist
  dist_self := greatCircleDist_self
  dist_comm := greatCircleDist_comm
  dist_triangle := greatCircleDist_triangle
  eq_of_dist_eq_zero := fun h => (greatCircleDist_eq_zero_iff _ _).1 h

end PoincareDisc

/-- Poincaré embedding `(x, y) ↦ (x, y, 1) / √(1 + x² + y²)`. -/
def poincareEmbed (z : ℝ × ℝ) : PoincareDisc :=
  let r := Real.sqrt (1 + z.1 ^ 2 + z.2 ^ 2)
  { val := vec3 (z.1 / r) (z.2 / r) (1 / r)
    norm_eq := by
      have hr : r ^ 2 = 1 + z.1 ^ 2 + z.2 ^ 2 := Real.sq_sqrt (by positivity)
      have hr0 : r ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by positivity))
      rw [norm_vec3]
      rw [show (z.1 / r) ^ 2 + (z.2 / r) ^ 2 + (1 / r) ^ 2 = 1 by
        field_simp [hr0]; nlinarith]
      exact Real.sqrt_one
    third_nonneg := by
      change 0 ≤ 1 / Real.sqrt (1 + z.1 ^ 2 + z.2 ^ 2)
      positivity }

/-- Upper half-equator `ℰ⁺` (`z = 0, y ≥ 0`). -/
def equatorPos : Set PoincareDisc :=
  { u | u.val 2 = 0 ∧ 0 ≤ u.val 1 }

/-- Hemicycle graphic `ℋ = {q = 0} ∪ ℰ⁺`, where `q = 1 + y`. -/
def hemicycle : Set PoincareDisc :=
  (poincareEmbed '' { z : ℝ × ℝ | 1 + z.2 = 0 }) ∪ equatorPos

/-- Open `ρ`-tube `{ u | dist(u, G) < ρ }` in the Poincaré disc. -/
def tube (G : Set PoincareDisc) (ρ : ℝ) : Set PoincareDisc :=
  { u | Metric.infDist u G < ρ }

/-- Predicate that a planar orbit `Γ ⊆ ℝ²` lies inside the `ρ`-tube about `G`. -/
def InTube (G : Set PoincareDisc) (ρ : ℝ) (Γ : Set (ℝ × ℝ)) : Prop :=
  poincareEmbed '' Γ ⊆ tube G ρ

/-- Hausdorff distance `d_H(Γ, G)` between the Poincaré embedding of `Γ` and `G`. -/
def cycleHausdorffDist (Γ : Set (ℝ × ℝ)) (G : Set PoincareDisc) : ℝ :=
  Metric.hausdorffDist (poincareEmbed '' Γ) G

abbrev Plane := ℝ × ℝ
abbrev Orbit := Set Plane
abbrev Graphic := Set PoincareDisc

/-- Vertical coordinate measured from the invariant line of the center. -/
def q (z : Plane) : ℝ := 1 + z.2
/-- Unperturbed center with components −y + Bx² and x(1+y). -/
def X_B (B : ℝ) : QuadField :=
  ⟨0, 0, -1, B, 0, 0, 0, 1, 0, 0, 1, 0⟩

/-- Five-parameter chart in the original plane with auxiliary parameter p = 2B − 1. -/
def chartField (p k α b δ : ℝ) : QuadField :=
  ⟨-k, b + α, -(1 + 2 * k), (1 + p) / 2, α, -k, δ, 1, 0, 0, 1, 0⟩

/-- Add −kq² + (b + αq)x and δ respectively to the two components of the center. -/
def Y (B k α b δ : ℝ) : QuadField := chartField (2 * B - 1) k α b δ
/-- The line q = 0 and the upper equator, including both horizontal endpoints. -/
abbrev H : Graphic := hemicycle

/-- Finite chain F(d) for d positive, comprising the segment and the parabolic arc. -/
def chain (d : ℝ) : Graphic :=
  let I := Icc (-(Real.sqrt d)⁻¹) (Real.sqrt d)⁻¹
  (fun x => poincareEmbed (x,-1)) '' I ∪
  (fun x => poincareEmbed (x,(1 + 2*d) * (1 - d*x^2) / (2*d) - 1)) '' I

/-- The graphic at a fixed base, finite on the negative side. -/
def boundary (B : ℝ) : Graphic := if B < 0 then chain (-B) else H
/-- Supremum of finite subsums of return orders for cycles entirely inside the open tube. -/
def N (X : QuadField) (G : Graphic) (ρ : ℝ) : ℕ∞ :=
  cycleMultiplicityIn X (InTube G ρ)

/-- Supremum of the tube count in an open coefficient ball. -/
def capacity (B η ρ : ℝ) : ℕ∞ :=
  ⨆ (X : QuadField) (_ : ‖X - X_B B‖ < η), N X (boundary B) ρ

/-- Infimum over all positive coefficient and tube radii at this base. -/
def cyclicity (B : ℝ) : ℕ∞ :=
  ⨅ (η : ℝ) (_ : 0 < η) (ρ : ℝ) (_ : 0 < ρ), capacity B η ρ

/-- Sharp value at a fixed base sufficiently near zero. -/
def fixedCount (B : ℝ) : ℕ := if B < 0 then 2 else 3
/-- One field has m distinct hyperbolic cycles each within ε of the entire graphic. -/
def Realizes (X : QuadField) (G : Graphic) (m : ℕ) (ε : ℝ) : Prop :=
  ∃ γ : Fin m → Orbit, Function.Injective γ ∧
    ∀ i, IsLimitCycle X (γ i) ∧ IsHyperbolic X (γ i) ∧ cycleHausdorffDist (γ i) G < ε

/-- Simultaneous approximation of base and graphic with the original x² coefficient fixed. -/
def SharpAt (B : ℝ) (m : ℕ) : Prop :=
  ∀ ε > 0, ∃ X : QuadField, X.p20 = B ∧ ‖X - X_B B‖ < ε ∧
    Realizes X (boundary B) m ε

/-- A single pair of radii for all twelve coefficients at zero. -/
def UniformUpper : Prop :=
  ∃ ρ > 0, ∃ η > 0, ∀ X : QuadField, ‖X - X_B 0‖ < η → N X H ρ ≤ 3

/-- Cyclicity and sharpness at each fixed sufficiently small base. -/
def FixedBases : Prop :=
  ∃ r > 0, ∀ B : ℝ, |B| < r →
    cyclicity B = fixedCount B ∧ SharpAt B (fixedCount B)

/-- Uniform bound, sharpness at zero, and the fixed-base assertions together. -/
def Theorem1 : Prop := UniformUpper ∧ SharpAt 0 3 ∧ FixedBases

/-- Theorem 1. The sharp common bound is three. The fixed-base values are two and three. -/
theorem theorem1 : Theorem1 := by sorry

/-- Root near one of the equation 1 − q − kq² = 0. -/
def q₀ (k : ℝ) := 2 / (1 + Real.sqrt (1 + 4*k))
/-- Triangle threshold as a function of k. -/
def Bstar (k : ℝ) := (1 - q₀ k) / (2 - q₀ k)
/-- Infinite-height threshold for the second row. -/
def kInf (B α : ℝ) := B * (1+B) * α^2 / ((1-B) * (1+2*B)^2)
/-- First applicable row of the five-row table, including its strict boundaries. -/
def bound (B k α : ℝ) : ℕ :=
  if α ≠ 0 ∧ k < 0 ∧ Bstar k < B then 3
  else if α ≠ 0 ∧ 0 < B ∧ 0 ≤ k ∧ k < kInf B α then 3
  else if α ≠ 0 ∧ B ≠ Bstar k then 2
  else if α = 0 ∧ k < 0 ∧ Bstar k < B then 2
  else 1

/-- One tube and one Euclidean neighborhood for every normalized field. -/
def ProjectionUpper : Prop :=
  ∃ ρ > 0, ∃ η > 0, ∀ B k α b δ : ℝ,
    Real.sqrt (B^2 + k^2 + α^2 + b^2 + δ^2) < η →
    N (Y B k α b δ) H ρ ≤ bound B k α

/-- Simultaneous realization along every prescribed sequence of triples. -/
def ProjectionSharp : Prop :=
  ∀ B k α : ℕ → ℝ, Tendsto B atTop (𝓝 0) → Tendsto k atTop (𝓝 0) →
    Tendsto α atTop (𝓝 0) →
    ∃ b δ : ℕ → ℝ, Tendsto b atTop (𝓝 0) ∧ Tendsto δ atTop (𝓝 0) ∧
      ∀ ε > 0, ∀ᶠ j in atTop,
        Realizes (Y (B j) (k j) (α j) (b j) (δ j)) H (bound (B j) (k j) (α j)) ε

/-- Slice bound and attainment as the parameters tend to zero. -/
def Theorem2 : Prop := ProjectionUpper ∧ ProjectionSharp

/-- Theorem 2. Fix B, k and α and vary b and δ to realize the sharp local count. -/
theorem theorem2 : Theorem2 := by sorry

/-! ## The fixed perturbation path -/

/-- Horizontal velocity at the turn with height u. -/
def G (B k α b δ u : ℝ) : ℝ :=
  1 - α*δ - u - k*u^2 - b*δ/u + B*δ^2/u^2

abbrev Params := ℝ × ℝ × ℝ × ℝ × ℝ

namespace Params

abbrev B (p : Params) := p.1
abbrev k (p : Params) := p.2.1
abbrev α (p : Params) := p.2.2.1
abbrev b (p : Params) := p.2.2.2.1
abbrev δ (p : Params) := p.2.2.2.2

/-- Field determined by the normalized tuple (B, k, α, b, δ). -/
def field (p : Params) := Y p.B p.k p.α p.b p.δ
/-- Horizontal velocity as a function of turning height. -/
def Gq (p : Params) := G p.B p.k p.α p.b p.δ

end Params

/-- Supremal q on the orbit image. -/
def Qmax (Γ : Orbit) : ℝ := sSup (q '' Γ)
/-- Solution of the given field on a closed time interval. -/
def Segment (X : QuadField) (γ : ℝ → Plane) (T : ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, HasDerivAt γ (X.eval (γ t)) t

/-- Positive first hit on a specified section, with time and endpoint. -/
def FirstHit (X : QuadField) (z : Plane) (S : Plane → Prop) (T : ℝ) (w : Plane) : Prop :=
  0 < T ∧ S w ∧ ∃ γ, Segment X γ T ∧ γ 0 = z ∧ γ T = w ∧ ∀ t ∈ Ioo 0 T, ¬S (γ t)

/-- Lower half-line on x = 0 used for returns. -/
def Bottom (z : Plane) : Prop := z.1 = 0 ∧ q z < 1/2
/-- Point on x = 0 with given q. -/
def bottomPt (h : ℝ) : Plane := (0,h-1)
/-- The point lies in a bounded component of the complement. -/
def Surrounds (Γ : Orbit) (z : Plane) : Prop :=
  z ∉ Γ ∧ Bornology.IsBounded (connectedComponentIn Γᶜ z)

namespace Transition

/-- Fixed slope 11/10 of the explicit perturbation. -/
def μ : ℝ := 11/10
/-- Keep the perturbation fixed and vary only B. -/
def line (k α b δ B : ℝ) : Params := (B,k,α,b,δ)
/-- Explicit subfamily with k = −h², α = h and b = −11h/10. -/
def sweep (h δ : ℝ) := line (-h^2) h (-μ*h) δ
/-- Unique equilibrium above the cutoff, with negative Jacobian determinant. -/
def UpperSaddle (X : QuadField) (z : Plane) :=
  4 < q z ∧ X.eval z = 0 ∧ (X.jacobian z).det < 0 ∧
  ∀ w, 4 ≤ q w → X.eval w = 0 → w = z

/-- Injective complete solution joining the upper saddle to itself, with that saddle adjoined. -/
def Homoclinic (X : QuadField) (z : Plane) (S : Orbit) :=
  UpperSaddle X z ∧ ∃ γ : ℝ → Plane,
    (∀ t, HasDerivAt γ (X.eval (γ t)) t) ∧ Bottom (γ 0) ∧
    Tendsto γ atBot (𝓝 z) ∧ Tendsto γ atTop (𝓝 z) ∧
    Function.Injective γ ∧ z ∉ range γ ∧ S = insert z (range γ)

/-- Each point of the first image is within ε of the second on the sphere. -/
def NearSet (S T : Orbit) (ε : ℝ) :=
  ∀ z ∈ S, ∃ w ∈ T, dist (poincareEmbed z) (poincareEmbed w) < ε

/-- Both one-sided proximity tests. -/
def Mutual (S T : Orbit) (ε : ℝ) := NearSet S T ε ∧ NearSet T S ε
/-- Mutual proximity at every scale eventually along the filter. -/
def Converges {ι : Type*} (f : ι → Orbit) (F : Filter ι) (T : Orbit) :=
  ∀ ε > 0, ∀ᶠ i in F, Mutual (f i) T ε

/-- Convergence of entire images in spherical Hausdorff distance. -/
def Approaches (Γ : ℝ → Orbit) (F : Filter ℝ) (C : Orbit) :=
  Tendsto (fun g => cycleHausdorffDist (Γ g) (poincareEmbed '' C)) F (𝓝 0)

/-- Simple hyperbolic branch with smooth maximum and continuous images. -/
structure Tracks (f : ℝ → Params) (Γ : ℝ → Orbit) (S : Set ℝ) : Prop where
  simple : ∀ g ∈ S, IsLimitCycle (f g).field (Γ g) ∧ IsHyperbolic (f g).field (Γ g)
  smooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun g => Qmax (Γ g)) S
  images : ∀ g ∈ S, Approaches Γ (𝓝[S] g) (Γ g)

/-- Double cycle with a smooth first return, nonzero second spatial derivative and negative parameter derivative of displacement. -/
def Nondegenerate (F : ℝ → Params) (B : ℝ) (Γ : Orbit) :=
  IsLimitCycle (F B).field Γ ∧ limitCycleMultiplicity (F B).field Γ = 2 ∧
  ∃ q : ℝ, bottomPt q ∈ Γ ∧ 0 < ((F B).field.eval (bottomPt q)).1 ∧
    ∃ D τ : ℝ × ℝ → ℝ,
      ContDiffAt ℝ (⊤ : ℕ∞) D (B,q) ∧ ContDiffAt ℝ (⊤ : ℕ∞) τ (B,q) ∧
      (∀ᶠ z in 𝓝 (B,q), Bottom (bottomPt z.2) ∧
        FirstHit (F z.1).field (bottomPt z.2) Bottom (τ z) (bottomPt (z.2+D z))) ∧
      D (B,q) = 0 ∧ deriv (fun t => D (B,t)) q = 0 ∧
      deriv (deriv (fun t => D (B,t))) q ≠ 0 ∧ deriv (fun t => D (t,q)) B < 0

/-- Allowed images at parameter g, including the merged cycle at j. -/
def Listed {X : Type*} (i j g : ℝ) (l m u d Γ : X) :=
  Γ = l ∨ g < j ∧ Γ = m ∨ g ∈ Ioo i j ∧ Γ = u ∨ g = j ∧ Γ = d

/-- Exact list of periodic images, branch ordering, fold and uniform proximity. -/
structure Diagram (F : ℝ → Params) (ρ ξ e i j : ℝ) (L M U : ℝ → Orbit) (D : Orbit) : Prop where
  birth : i ∈ Ioo (-e) 0
  fold : j ∈ Ioo 0 e
  inner : Tracks F L (Icc (-e) e)
  middle : Tracks F M (Ico (-e) j)
  outer : Tracks F U (Ioo i j)
  first : ∀ g ∈ Ico (-e) j, Qmax (L g) < Qmax (M g)
  next : ∀ g ∈ Ioo i j, Qmax (M g) < Qmax (U g)
  last : Qmax (L j) < Qmax D
  coalesce : Approaches M (𝓝[<] j) D ∧ Approaches U (𝓝[<] j) D
  contact : Nondegenerate F j D
  exactly : ∀ g, |g| ≤ e → ∀ Γ, IsPeriodicOrbit (F g).field Γ ∧ InTube H ρ Γ ↔
    Listed i j g (L g) (M g) (U g) D Γ
  near : ∀ g, |g| ≤ e → ∀ Γ, IsPeriodicOrbit (F g).field Γ → InTube H ρ Γ →
    cycleHausdorffDist Γ H < ξ

/-- The diagram together with a genuine saddle loop and the outer branch limit at birth. -/
structure Scenario (F : ℝ → Params) (ρ ξ e i j : ℝ)
    (L M U : ℝ → Orbit) (D S : Orbit) (z : Plane) : Prop
    extends Diagram F ρ ξ e i j L M U D where
  loop : Homoclinic (F i).field z S
  compact : IsCompact S
  excluded : ¬ IsPeriodicOrbit (F i).field S
  included : InTube H ρ S
  loop_near : cycleHausdorffDist S H ≤ ξ
  birth_limit : Approaches U (𝓝[>] i) S
  birth_both : Converges U (𝓝[>] i) S

/-- The second curve lies inside the first. -/
def Encloses (Λ Γ : Orbit) := ∀ z ∈ Γ, Surrounds Λ z
/-- Geometric nesting of branches, saddle loop and double cycle. -/
structure Arrangement (e i j : ℝ) (L M U : ℝ → Orbit) (D S : Orbit) : Prop where
  first : ∀ B ∈ Ico (-e) j, Encloses (M B) (L B)
  next : ∀ B ∈ Ioo i j, Encloses (U B) (M B) ∧ Encloses (U B) (L B)
  birth : Encloses S (M i) ∧ Encloses S (L i)
  fold : Encloses D (L j)

/-- The explicit perturbation realizes the entire nested diagram with the stated counts. -/
def Physical (ρ ξ h δ e i j : ℝ) :=
  (∀ B, Y B (-h^2) h (-(11/10)*h) δ - X_B B = Y 0 (-h^2) h (-(11/10)*h) δ - X_B 0) ∧
  ∃ L M U D S z, Scenario (sweep h δ) ρ ξ e i j L M U D S z ∧
    Arrangement e i j L M U D S ∧
    (∀ B ∈ Icc (-e) i, N (sweep h δ B).field H ρ = 2) ∧
    (∀ B ∈ Ioo i j, N (sweep h δ B).field H ρ = 3) ∧
    N (sweep h δ j).field H ρ = 3 ∧
    (∀ B ∈ Ioc j e, N (sweep h δ B).field H ρ = 1)

end Transition
open Transition in
/-- One common tube, a sequence of fixed perturbations and complete birth-to-fold diagrams. -/
def Theorem3 :=
  ∃ ρ > 0, ∃ k α b δ e i j ξ : ℕ → ℝ,
    Tendsto (fun n => (k n,α n,b n,δ n)) atTop (𝓝 0) ∧
    Tendsto e atTop (𝓝 0) ∧ Tendsto i atTop (𝓝 0) ∧ Tendsto j atTop (𝓝 0) ∧
    Tendsto ξ atTop (𝓝 0) ∧
    ∀ n, k n < 0 ∧ 0 < ξ n ∧
      (∀ B, Y B (k n) (α n) (b n) (δ n) - X_B B = Y 0 (k n) (α n) (b n) (δ n) - X_B 0) ∧
      ∃ L M U D S z, Scenario (line (k n) (α n) (b n) (δ n)) ρ (ξ n) (e n) (i n) (j n)
          L M U D S z ∧
        (∀ B ∈ Icc (-(e n)) (i n), N (Y B (k n) (α n) (b n) (δ n)) H ρ = 2) ∧
        (∀ B ∈ Ioo (i n) (j n), N (Y B (k n) (α n) (b n) (δ n)) H ρ = 3) ∧
        N (Y (j n) (k n) (α n) (b n) (δ n)) H ρ = 3 ∧
        (∀ B ∈ Ioc (j n) (e n), N (Y B (k n) (α n) (b n) (δ n)) H ρ = 1)

/-- Theorem 3. A third cycle appears at a negative saddle loop. The outer pair folds at positive B. -/
theorem theorem3 : Theorem3 := by sorry

open Transition in
/-- Theorem 3, orbit form. The explicit path also gives geometric enclosure for all small h > 0. -/
theorem theorem3_orbits :
    ∃ ρ > 0, ∃ a ∈ Ioc (0:ℝ) (1/16), ∃ C > (0:ℝ), ∃ δ i j ξ : ℝ → ℝ,
      Tendsto (fun h => (-(h^2),h,-(11/10)*h,δ h)) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto i (𝓝[>] 0) (𝓝 0) ∧ Tendsto j (𝓝[>] 0) (𝓝 0) ∧
      Tendsto ξ (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ h in 𝓝[>] 0, δ h ∈ Ioo 0 (C*h^2) ∧ ξ h ∈ Ioo 0 ρ ∧
        Physical ρ (ξ h) h (δ h) (h^2*a) (i h) (j h) := by sorry

/-! ## Coefficient cost and whole-orbit separation -/
namespace Distance

/-- Cost in the original twelve coefficients relative to the negative base. -/
def coeffDist (d : ℝ) (Y : QuadField) := ‖Y-X_B (-d)‖
/-- Largest of the three whole-image distances from the finite chain. -/
def setDist (d : ℝ) (γ : Fin 3 → Orbit) :=
  Finset.univ.sup' Finset.univ_nonempty (fun j => cycleHausdorffDist (γ j) (chain d))

/-- Sharp constant on the square-root scale at limiting cost ratio r. -/
def trade (r : ℝ) := 1 - Real.sqrt ((1+Real.sqrt (2*r^2-1))/2)
/-- Eventually positive d tending to zero and three distinct cycles converging to H in the same varying field. -/
structure Family {ι : Type*} (F : Filter ι) (D : ι → ℝ) (Y : ι → QuadField)
    (Γ : ι → Fin 3 → Orbit) : Prop where
  positive : ∀ᶠ i in F, 0 < D i
  small : Tendsto D F (𝓝 0)
  field : Tendsto Y F (𝓝 (X_B 0))
  cycles : ∀ᶠ i in F, Function.Injective (Γ i) ∧ ∀ j, IsLimitCycle (Y i) (Γ i j)
  near : ∀ ε > 0, ∀ᶠ i in F, ∀ j, cycleHausdorffDist (Γ i j) H < ε

/-- A family attaining both ratios, including the finer scale at r = 1. -/
def Attains (r : ℝ) : Prop :=
  ∃ (Y : ℝ → QuadField) (Γ : ℝ → Fin 3 → Orbit),
    Family (𝓝[>] 0) id Y Γ ∧
    (∀ᶠ d : ℝ in 𝓝[>] 0, ∀ j, IsHyperbolic (Y d) (Γ d j)) ∧
    Tendsto (fun d => coeffDist d (Y d)/d) (𝓝[>] 0) (𝓝 r) ∧
    Tendsto (fun d => setDist d (Γ d)/Real.sqrt d) (𝓝[>] 0) (𝓝 (trade r)) ∧
    (r = 1 → Tendsto (fun d => setDist d (Γ d)/d) (𝓝[>] 0) (𝓝 1))

end Distance
open Distance in
/-- Lower limits in the extended reals over arbitrary filters and simultaneous attainments. -/
def Theorem4.{u} : Prop :=
  (∀ {ι : Type u} {F : Filter ι} {D : ι → ℝ} {Y : ι → QuadField} {Γ : ι → Fin 3 → Orbit},
    Family F D Y Γ →
    ((1/Real.sqrt 2:ℝ) : EReal) ≤ liminf (fun i => (↑(coeffDist (D i) (Y i)/D i) : EReal)) F ∧
    (1:EReal) ≤ liminf (fun i => (↑(setDist (D i) (Γ i)/D i) : EReal)) F ∧
    ∀ r ∈ Icc (1/Real.sqrt 2) 1,
      Tendsto (fun i => coeffDist (D i) (Y i)/D i) F (𝓝 r) →
      (trade r : EReal) ≤ liminf (fun i => (↑(setDist (D i) (Γ i)/Real.sqrt (D i)) : EReal)) F) ∧
  (∀ r ∈ Icc (1/Real.sqrt 2) 1, Attains r)

/-- Theorem 4. Sharp lower bounds for cost and separation, with the full trade-off curve. -/
theorem theorem4 : Theorem4 := by sorry

/-! ## Triple cycles and physical first passages -/

/-- Point with zero vertical velocity at height Q when Q is positive. -/
def upperTurn (δ Q : ℝ) : Plane := (-δ / Q, Q - 1)
/-- Existence of a first positive hit. -/
def Reaches (X : QuadField) (z : Plane) (S : Plane → Prop) : Prop :=
  ∃ u : ℝ × Plane, FirstHit X z S u.1 u.2

/-- Chosen first-hit time and endpoint, with default zero away from the domain. -/
def hit (X : QuadField) (z : Plane) (S : Plane → Prop) : ℝ × Plane := by
  classical
  exact if h : Reaches X z S then h.choose else 0

/-- Lower half-line with its endpoint included. -/
def ClosedBottom (z : Plane) : Prop := z.1 = 0 ∧ q z ≤ 1/2
/-- Reach the lower section without touching even its closure earlier. -/
def Clear (X : QuadField) (z : Plane) : Prop :=
  ∃ T > 0, ∃ γ, Segment X γ T ∧ γ 0 = z ∧ Bottom (γ T) ∧
    ∀ t ∈ Ico 0 T, ¬ClosedBottom (γ t)

namespace Params

/-- Shoot from the upper turn with signed time scale σ. -/
def shot (p : Params) (σ Q : ℝ) : ℝ × Plane :=
  hit (σ • p.field) (upperTurn p.δ Q) Bottom

/-- Height at the first hit. -/
def arrival (p : Params) (σ Q : ℝ) : ℝ := q (p.shot σ Q).2
/-- Forward arrival height. -/
def FL (p : Params) := p.arrival 1
/-- Backward arrival height. -/
def FR (p : Params) := p.arrival (-1)
/-- Difference of the two arrivals. -/
def f (p : Params) (Q : ℝ) := p.FL Q - p.FR Q
/-- Scaled log ratio of the two height derivatives. -/
def D (p : Params) (d Q : ℝ) := d * Real.log (deriv p.FL Q / deriv p.FR Q)
/-- Positive height and strictly leftward velocity at the turn. -/
def regular (p : Params) (Q : ℝ) : Prop := 0 < Q ∧ p.Gq Q < 0
/-- Both actual first passages exist. -/
def passes (p : Params) (Q : ℝ) : Prop :=
  Reaches p.field (upperTurn p.δ Q) Bottom ∧
  Reaches ((-1:ℝ) • p.field) (upperTurn p.δ Q) Bottom

/-- Unobstructed first hit with positive original horizontal speed at arrival. -/
def transShot (p : Params) (σ Q : ℝ) : Prop :=
  Q ≠ 0 ∧ σ ≠ 0 ∧ Clear (σ • p.field) (upperTurn p.δ Q) ∧
    0 < (p.field.eval (p.shot σ Q).2).1

/-- Regular turn with both passages transverse and clear. -/
def openTurn (p : Params) (Q : ℝ) : Prop :=
  p.regular Q ∧ p.transShot 1 Q ∧ p.transShot (-1) Q

/-- A periodic image with maximum Q if one exists, empty otherwise. -/
def rootOrbit (p : Params) (Q : ℝ) : Orbit := by
  classical
  exact if h : ∃ Γ : Orbit, IsPeriodicOrbit p.field Γ ∧ Qmax Γ = Q then h.choose else ∅

end Params
namespace Mixed

/-- Triples of reals for either the prescribed or the unknown coordinates. -/
abbrev Space := ℝ × ℝ × ℝ

/-- Prescribe the triple and fill in b and δ. -/
def chosen (x : Space) (b δ : ℝ) : Params := (x.1,x.2.1,x.2.2,b,δ)

end Mixed
namespace Cusp
open Mixed

/-- Open regular turn solving the three equations with z = Q and d = 1. -/
def Triple (p : Params) (Q : ℝ) : Prop :=
  p.openTurn Q ∧ p.f Q = 0 ∧ p.D 1 Q = 0 ∧ deriv (p.D 1) Q = 0

/-- Unknowns (b, δ, Q) solve the equations over the prescribed triple. -/
def Solves (x y : Space) : Prop := Triple (chosen x y.1 y.2.1) y.2.2
/-- Solution in a fixed open neighborhood above a common height cutoff. -/
def InRange (ε M : ℝ) (x y : Space) : Prop :=
  ‖chosen x y.1 y.2.1‖ < ε ∧ M < y.2.2 ∧ Solves x y

/-- Splitting by varying only b and δ with all three images close to the triple cycle. -/
def Nearby (x y : Space) : Prop :=
  ∀ η > 0, ∃ b δ : ℝ, dist (b,δ) (y.1,y.2.1) < η ∧
    Realizes (chosen x b δ).field
      (poincareEmbed '' (chosen x y.1 y.2.1).rootOrbit y.2.2) 3 η

/-- Actual triple cycle with the specified height and the nearby splitting. -/
def Cycle (x y : Space) : Prop :=
  let p := chosen x y.1 y.2.1
  let Q := y.2.2
  let Γ := p.rootOrbit Q
  IsLimitCycle p.field Γ ∧ limitCycleMultiplicity p.field Γ = 3 ∧ Qmax Γ = Q ∧ Nearby x y

/-- Small coefficients, diverging height and convergence to H along the three-cycle region. -/
def Approaches (g : Space → Space) : Prop :=
  ∀ η > 0, ∀ᶠ x in 𝓝 (0:Space), bound x.1 x.2.1 x.2.2 = 3 →
    let p := chosen x (g x).1 (g x).2.1
    let Q := (g x).2.2
    ‖p‖ < η ∧ Q⁻¹ < η ∧ cycleHausdorffDist (p.rootOrbit Q) H < η

/-- Pair of free parameters and a high cycle of multiplicity at least three in range. -/
def Physical (ε M : ℝ) (x : Space) (w : Plane × Orbit) :=
  let p := chosen x w.1.1 w.1.2
  ‖p‖ < ε ∧ M < Qmax w.2 ∧ IsLimitCycle p.field w.2 ∧ 3 ≤ limitCycleMultiplicity p.field w.2

/-- Actual pair and orbit image determined by a solution. -/
def imageAt (x y : Space) : Plane × Orbit :=
  ((y.1,y.2.1),(chosen x y.1 y.2.1).rootOrbit y.2.2)

/-- Derivative ratio in a new turning coordinate Q = χ(z), with d multiplying the logarithm. -/
def chartD (p : Params) (d : ℝ) (χ : ℝ → ℝ) (z : ℝ) :=
  d * Real.log (deriv (p.FL ∘ χ) z / deriv (p.FR ∘ χ) z)

/-- Three equations with both first passages at a regular turn. -/
def PassageEquations (p : Params) (χ : ℝ → ℝ) (d z : ℝ) :=
  p.regular (χ z) ∧ p.passes (χ z) ∧
    (p.FL ∘ χ) z - (p.FR ∘ χ) z = 0 ∧
    chartD p d χ z = 0 ∧ deriv (chartD p d χ) z = 0

end Cusp
open Cusp Mixed in
/-- Analytic selection, uniqueness in range, convergence and splitting of triple cycles. -/
def Theorem21 : Prop :=
  ∃ ε > 0, ∃ M ≥ (256:ℝ), ∃ g : Space → Space, Approaches g ∧
    ∀ᶠ x in 𝓝 (0:Space), bound x.1 x.2.1 x.2.2 = 3 →
      InRange ε M x (g x) ∧ (∀ y, InRange ε M x y → y = g x) ∧
        AnalyticAt ℝ g x ∧ Cycle x (g x)

/-- Theorem 21. Each small slice allowing three cycles has one high cusp. -/
theorem theorem21 : Theorem21 := by sorry

open Cusp Mixed in
/-- Theorem 21, physical form. Uniqueness among actual high cycles and in every increasing turning coordinate. -/
theorem theorem21_passages :
    ∃ ε > 0, ∃ M ≥ (256:ℝ), ∃ g : Space → Space, Approaches g ∧
      ∀ᶠ x in 𝓝 (0:Space), bound x.1 x.2.1 x.2.2 = 3 →
        AnalyticAt ℝ g x ∧ Cycle x (g x) ∧
        (∀ w, Physical ε M x w ↔ w = imageAt x (g x)) ∧
        ∀ (b δ : ℝ) (χ : ℝ → ℝ) (d z : ℝ), 0 < d →
          (∀ᶠ t in 𝓝 z, 0 < deriv χ t) →
          (‖chosen x b δ‖ < ε ∧ M < χ z ∧ PassageEquations (chosen x b δ) χ d z ↔
            (b,δ,χ z) = g x) := by sorry

/-! ## Exact radii in two coefficient spaces -/
namespace Radius

abbrev Z := ℝ × ℝ × ℝ × ℝ × ℝ
abbrev Z.p (z : Z) := z.1
abbrev Z.l (z : Z) := z.2.1
abbrev Z.v (z : Z) := z.2.2.1
abbrev Z.r (z : Z) := z.2.2.2.1
abbrev Z.t (z : Z) := z.2.2.2.2

/-- Base in the symmetric coefficient space with coordinates p, ℓ, v, r, t. -/
def z₀ : Z := (0,-1,0,1,1)
/-- Symmetric field with original x² coefficient −β. -/
def sym (β : ℝ) (z : Z) : QuadField :=
  ⟨z.p,0,z.l,-β,0,z.v,0,z.r,0,0,z.t,0⟩

/-- Polynomial defining the separating hypersurface. -/
def psi (β : ℝ) (z : Z) : ℝ :=
  z.v * (z.p*z.t^2 - z.l*z.r*z.t + z.v*z.r^2) - β*(z.t+β)*(z.l^2-4*z.p*z.v)

/-- Euclidean inner product on the five coefficients. -/
def dot (x y : Z) := x.p*y.p + x.l*y.l + x.v*y.v + x.r*y.r + x.t*y.t
/-- Five partial derivatives of ψ in the symmetric coefficients. -/
def grad (β : ℝ) (z : Z) : Z :=
  (z.v*z.t^2 + 4*β*(z.t+β)*z.v,
   -z.v*z.r*z.t - 2*β*(z.t+β)*z.l,
   z.p*z.t^2 - z.l*z.r*z.t + 2*z.v*z.r^2 + 4*β*(z.t+β)*z.p,
   z.v*(-z.l*z.t+2*z.v*z.r),
   z.v*(2*z.p*z.t-z.l*z.r) - β*(z.l^2-4*z.p*z.v))

/-- Partial derivative of ψ with respect to β. -/
def partialBeta (β : ℝ) (z : Z) := -(z.t+2*β)*(z.l^2-4*z.p*z.v)
/-- Squared Euclidean distance from the base. -/
def square (z : Z) := dot (z-z₀) (z-z₀)
/-- Unknown β, symmetric coefficients and multiplier. -/
abbrev Space := ℝ × Z × ℝ

/-- Reference point for both local inverses. -/
def seed : Space := (0,z₀,0)
/-- Right-hand side with only the first coordinate nonzero. -/
def target (β : ℝ) : Space := (β,0,0)
/-- Lagrange multiplier equations at fixed β. -/
def Equations (β : ℝ) (z : Z) (μ : ℝ) :=
  z - z₀ = μ • grad β z ∧ psi β z = 0

/-- Fixed-coefficient system with β copied through. -/
def system (x : Space) : Space :=
  (x.1, x.2.1-z₀-x.2.2 • grad x.1 x.2.1, psi x.1 x.2.1)

/-- Auxiliary for Theorem 25. Existence of a local analytic inverse for the fixed-coefficient system. -/
theorem exists_solution :
    ∃ G : Space → Space, ContDiffAt ℝ ω G 0 ∧ G 0 = seed ∧
      (∀ᶠ u in 𝓝 seed, G (system u) = u) ∧ (∀ᶠ w in 𝓝 0, system (G w) = w) := by sorry

/-- Choose such a local inverse. Only its germ at zero enters the result. -/
def back := Classical.choose exists_solution
/-- Projected symmetric coefficients z(β). -/
def foot (β : ℝ) := (back (target β)).2.1
/-- Lagrange multiplier λ(β). -/
def multiplier (β : ℝ) := (back (target β)).2.2
/-- Stationary cost parameter in the free problem. -/
def parameter (x : Space) := x.1 - x.2.2 * partialBeta x.1 x.2.1
/-- Replace the first coordinate of the fixed system by the stationary cost parameter. -/
def full (x : Space) : Space := (parameter x,(system x).2)
/-- Auxiliary for Theorem 25. Existence of a local analytic inverse for the free-coefficient system. -/
theorem exists_full :
    ∃ G : Space → Space, ContDiffAt ℝ ω G 0 ∧ G 0 = seed ∧
      (∀ᶠ u in 𝓝 seed, G (full u) = u) ∧ (∀ᶠ w in 𝓝 0, full (G w) = w) := by sorry

/-- Choose the free-system local inverse near zero. -/
def free := Classical.choose exists_full
/-- Free optimizer β as a function of D. -/
def root (D : ℝ) := (free (target D)).1
/-- Symmetric field at the projected coefficients. -/
def closest (β : ℝ) := sym β (foot β)
/-- Distance to the fixed-coefficient projection. -/
def Rfix (β : ℝ) := Real.sqrt (square (foot β))
/-- Distance to the free projection, including the x² cost. -/
def Rall (D : ℝ) := Real.sqrt ((D-root D)^2 + Rfix (root D)^2)
/-- Scalar stationary relation for the free optimizer. -/
def scalar (β : ℝ) := β + (1/2 : ℝ)*deriv (fun b => Rfix b ^ 2) β
/-- Impose the original x² constraint exactly when fixed is true. -/
def eligible (fixed : Bool) (D : ℝ) (Y : QuadField) := fixed = true → Y.p20 = -D
/-- Eligible fields with total tube multiplicity exactly three. -/
def three (fixed : Bool) (ρ D : ℝ) : Set QuadField :=
  {Y | eligible fixed D Y ∧ N Y H ρ = 3}

/-- Unique nearest point of the closure at distance R, outside the three-count locus. -/
def Nearest (fixed : Bool) (ρ D : ℝ) (W : QuadField) (R : ℝ) : Prop :=
  W ∈ closure (three fixed ρ D) ∧ W ∉ three fixed ρ D ∧ ‖W-X_B (-D)‖ = R ∧
    ∀ Y ∈ closure (three fixed ρ D), Y ≠ W → R < ‖Y-X_B (-D)‖

/-- Universal bound on the closed ball and simultaneous hyperbolic attainment. -/
def Maximum (fixed : Bool) (ρ D e : ℝ) (m : ℕ) : Prop :=
  (∀ Y, eligible fixed D Y → ‖Y-X_B (-D)‖ ≤ e → N Y H ρ ≤ m) ∧
  ∃ Y, eligible fixed D Y ∧ ‖Y-X_B (-D)‖ ≤ e ∧ Realizes Y H m ρ ∧ N Y H ρ = m

/-- Two at and below the radius, three strictly above it. -/
def Threshold (fixed : Bool) (ρ D e R : ℝ) : Prop :=
  Maximum fixed ρ D e (if e ≤ R then 2 else 3)

/-- Both nearest points and both thresholds for every sufficiently thin fixed tube. -/
def Exact : Prop := ∃ r > 0, ∀ ρ ∈ Ioc 0 r, ∃ η > 0, ∀ D ∈ Ioo 0 η,
    Nearest true ρ D (closest D) (Rfix D) ∧
    Nearest false ρ D (closest (root D)) (Rall D) ∧
    ∀ e ∈ Ioo 0 η, Threshold true ρ D e (Rfix D) ∧ Threshold false ρ D e (Rall D)

end Radius
open Radius Asymptotics in
/-- Analytic germs, local uniqueness, inverse relation, exact thresholds and one-sided expansions. -/
def Theorem25 : Prop :=
  foot 0 = z₀ ∧ multiplier 0 = 0 ∧ root 0 = 0 ∧
  AnalyticAt ℝ foot 0 ∧ AnalyticAt ℝ multiplier 0 ∧ AnalyticAt ℝ root 0 ∧
  (∀ᶠ β in 𝓝 0, Equations β (foot β) (multiplier β)) ∧
  (∀ᶠ x in 𝓝 seed, Equations x.1 x.2.1 x.2.2 → x.2.1 = foot x.1 ∧ x.2.2 = multiplier x.1) ∧
  (∀ᶠ D in 𝓝 0, scalar (root D) = D) ∧
  (∀ᶠ β in 𝓝 0, root (scalar β) = β) ∧
  Exact ∧
  ((fun d => Rfix d-(d-3/2*d^3)) =O[𝓝[>] 0] (fun d : ℝ => d^4)) ∧
  ((fun d => Rall d/(d/Real.sqrt 2)-(1-3/16*d^2)) =O[𝓝[>] 0] (fun d : ℝ => d^3))

/-- Theorem 25. Exact perturbation radii in the free and constrained problems. -/
theorem theorem25 : Theorem25 := by sorry

end CrossZero
