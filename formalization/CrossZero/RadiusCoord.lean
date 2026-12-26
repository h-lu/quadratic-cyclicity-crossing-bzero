module

public import CrossZero.TheoremTwo

@[expose] public section

/-! Coefficient projections for the Euclidean space of quadratic fields. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.QuadField

variable {n : ℕ∞ω}

def coord (i : Fin 12) : QuadField →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp toFinCLE.toContinuousLinearMap

@[fun_prop] lemma contDiff_p00 : ContDiff ℝ n p00 := (coord 0).contDiff
@[fun_prop] lemma continuous_p00 : Continuous p00 := (coord 0).continuous
@[simp] lemma zero_p00 : (0 : QuadField).p00 = 0 := rfl
@[simp] lemma sub_p00 (X Y : QuadField) : (X - Y).p00 = X.p00 - Y.p00 := rfl
@[simp] lemma add_p00 (X Y : QuadField) : (X + Y).p00 = X.p00 + Y.p00 := rfl
@[simp] lemma smul_p00 (c : ℝ) (X : QuadField) : (c • X).p00 = c * X.p00 := rfl

@[fun_prop] lemma contDiff_p10 : ContDiff ℝ n p10 := (coord 1).contDiff
@[fun_prop] lemma continuous_p10 : Continuous p10 := (coord 1).continuous
@[simp] lemma zero_p10 : (0 : QuadField).p10 = 0 := rfl
@[simp] lemma sub_p10 (X Y : QuadField) : (X - Y).p10 = X.p10 - Y.p10 := rfl
@[simp] lemma add_p10 (X Y : QuadField) : (X + Y).p10 = X.p10 + Y.p10 := rfl
@[simp] lemma smul_p10 (c : ℝ) (X : QuadField) : (c • X).p10 = c * X.p10 := rfl

@[fun_prop] lemma contDiff_p01 : ContDiff ℝ n p01 := (coord 2).contDiff
@[fun_prop] lemma continuous_p01 : Continuous p01 := (coord 2).continuous
@[simp] lemma zero_p01 : (0 : QuadField).p01 = 0 := rfl
@[simp] lemma sub_p01 (X Y : QuadField) : (X - Y).p01 = X.p01 - Y.p01 := rfl
@[simp] lemma add_p01 (X Y : QuadField) : (X + Y).p01 = X.p01 + Y.p01 := rfl
@[simp] lemma smul_p01 (c : ℝ) (X : QuadField) : (c • X).p01 = c * X.p01 := rfl

@[fun_prop] lemma contDiff_p20 : ContDiff ℝ n p20 := (coord 3).contDiff
@[fun_prop] lemma continuous_p20 : Continuous p20 := (coord 3).continuous
@[simp] lemma zero_p20 : (0 : QuadField).p20 = 0 := rfl
@[simp] lemma sub_p20 (X Y : QuadField) : (X - Y).p20 = X.p20 - Y.p20 := rfl
@[simp] lemma add_p20 (X Y : QuadField) : (X + Y).p20 = X.p20 + Y.p20 := rfl
@[simp] lemma smul_p20 (c : ℝ) (X : QuadField) : (c • X).p20 = c * X.p20 := rfl

@[fun_prop] lemma contDiff_p11 : ContDiff ℝ n p11 := (coord 4).contDiff
@[fun_prop] lemma continuous_p11 : Continuous p11 := (coord 4).continuous
@[simp] lemma zero_p11 : (0 : QuadField).p11 = 0 := rfl
@[simp] lemma sub_p11 (X Y : QuadField) : (X - Y).p11 = X.p11 - Y.p11 := rfl
@[simp] lemma add_p11 (X Y : QuadField) : (X + Y).p11 = X.p11 + Y.p11 := rfl
@[simp] lemma smul_p11 (c : ℝ) (X : QuadField) : (c • X).p11 = c * X.p11 := rfl

@[fun_prop] lemma contDiff_p02 : ContDiff ℝ n p02 := (coord 5).contDiff
@[fun_prop] lemma continuous_p02 : Continuous p02 := (coord 5).continuous
@[simp] lemma zero_p02 : (0 : QuadField).p02 = 0 := rfl
@[simp] lemma sub_p02 (X Y : QuadField) : (X - Y).p02 = X.p02 - Y.p02 := rfl
@[simp] lemma add_p02 (X Y : QuadField) : (X + Y).p02 = X.p02 + Y.p02 := rfl
@[simp] lemma smul_p02 (c : ℝ) (X : QuadField) : (c • X).p02 = c * X.p02 := rfl

@[fun_prop] lemma contDiff_q00 : ContDiff ℝ n q00 := (coord 6).contDiff
@[fun_prop] lemma continuous_q00 : Continuous q00 := (coord 6).continuous
@[simp] lemma zero_q00 : (0 : QuadField).q00 = 0 := rfl
@[simp] lemma sub_q00 (X Y : QuadField) : (X - Y).q00 = X.q00 - Y.q00 := rfl
@[simp] lemma add_q00 (X Y : QuadField) : (X + Y).q00 = X.q00 + Y.q00 := rfl
@[simp] lemma smul_q00 (c : ℝ) (X : QuadField) : (c • X).q00 = c * X.q00 := rfl

@[fun_prop] lemma contDiff_q10 : ContDiff ℝ n q10 := (coord 7).contDiff
@[fun_prop] lemma continuous_q10 : Continuous q10 := (coord 7).continuous
@[simp] lemma zero_q10 : (0 : QuadField).q10 = 0 := rfl
@[simp] lemma sub_q10 (X Y : QuadField) : (X - Y).q10 = X.q10 - Y.q10 := rfl
@[simp] lemma add_q10 (X Y : QuadField) : (X + Y).q10 = X.q10 + Y.q10 := rfl
@[simp] lemma smul_q10 (c : ℝ) (X : QuadField) : (c • X).q10 = c * X.q10 := rfl

@[fun_prop] lemma contDiff_q01 : ContDiff ℝ n q01 := (coord 8).contDiff
@[fun_prop] lemma continuous_q01 : Continuous q01 := (coord 8).continuous
@[simp] lemma zero_q01 : (0 : QuadField).q01 = 0 := rfl
@[simp] lemma sub_q01 (X Y : QuadField) : (X - Y).q01 = X.q01 - Y.q01 := rfl
@[simp] lemma add_q01 (X Y : QuadField) : (X + Y).q01 = X.q01 + Y.q01 := rfl
@[simp] lemma smul_q01 (c : ℝ) (X : QuadField) : (c • X).q01 = c * X.q01 := rfl

@[fun_prop] lemma contDiff_q20 : ContDiff ℝ n q20 := (coord 9).contDiff
@[fun_prop] lemma continuous_q20 : Continuous q20 := (coord 9).continuous
@[simp] lemma zero_q20 : (0 : QuadField).q20 = 0 := rfl
@[simp] lemma sub_q20 (X Y : QuadField) : (X - Y).q20 = X.q20 - Y.q20 := rfl
@[simp] lemma add_q20 (X Y : QuadField) : (X + Y).q20 = X.q20 + Y.q20 := rfl
@[simp] lemma smul_q20 (c : ℝ) (X : QuadField) : (c • X).q20 = c * X.q20 := rfl

@[fun_prop] lemma contDiff_q11 : ContDiff ℝ n q11 := (coord 10).contDiff
@[fun_prop] lemma continuous_q11 : Continuous q11 := (coord 10).continuous
@[simp] lemma zero_q11 : (0 : QuadField).q11 = 0 := rfl
@[simp] lemma sub_q11 (X Y : QuadField) : (X - Y).q11 = X.q11 - Y.q11 := rfl
@[simp] lemma add_q11 (X Y : QuadField) : (X + Y).q11 = X.q11 + Y.q11 := rfl
@[simp] lemma smul_q11 (c : ℝ) (X : QuadField) : (c • X).q11 = c * X.q11 := rfl

@[fun_prop] lemma contDiff_q02 : ContDiff ℝ n q02 := (coord 11).contDiff
@[fun_prop] lemma continuous_q02 : Continuous q02 := (coord 11).continuous
@[simp] lemma zero_q02 : (0 : QuadField).q02 = 0 := rfl
@[simp] lemma sub_q02 (X Y : QuadField) : (X - Y).q02 = X.q02 - Y.q02 := rfl
@[simp] lemma add_q02 (X Y : QuadField) : (X + Y).q02 = X.q02 + Y.q02 := rfl
@[simp] lemma smul_q02 (c : ℝ) (X : QuadField) : (c • X).q02 = c * X.q02 := rfl

lemma contDiff_iff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → QuadField} :
    ContDiff ℝ n f ↔
      ContDiff ℝ n (fun u => (f u).p00) ∧
      ContDiff ℝ n (fun u => (f u).p10) ∧
      ContDiff ℝ n (fun u => (f u).p01) ∧
      ContDiff ℝ n (fun u => (f u).p20) ∧
      ContDiff ℝ n (fun u => (f u).p11) ∧
      ContDiff ℝ n (fun u => (f u).p02) ∧
      ContDiff ℝ n (fun u => (f u).q00) ∧
      ContDiff ℝ n (fun u => (f u).q10) ∧
      ContDiff ℝ n (fun u => (f u).q01) ∧
      ContDiff ℝ n (fun u => (f u).q20) ∧
      ContDiff ℝ n (fun u => (f u).q11) ∧
      ContDiff ℝ n (fun u => (f u).q02) := by
  constructor
  · intro h
    exact ⟨contDiff_p00.comp h,
      contDiff_p10.comp h,
      contDiff_p01.comp h,
      contDiff_p20.comp h,
      contDiff_p11.comp h,
      contDiff_p02.comp h,
      contDiff_q00.comp h,
      contDiff_q10.comp h,
      contDiff_q01.comp h,
      contDiff_q20.comp h,
      contDiff_q11.comp h,
      contDiff_q02.comp h⟩
  rintro ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11⟩
  have hc : ContDiff ℝ n (toFinCLE ∘ f) := by
    rw [contDiff_pi]
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
    · exact h7
    · exact h8
    · exact h9
    · exact h10
    · exact h11
  simpa [Function.comp_def] using toFinCLE.symm.contDiff.comp hc

def evalAt (z : Plane) : QuadField →L[ℝ] Plane :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => X.eval z
      map_add' := by intro X Y; ext <;> simp [eval] <;> ring
      map_smul' := by intro c X; ext <;> simp [eval] <;> ring }

@[simp] lemma evalAt_apply (z : Plane) (X : QuadField) : evalAt z X = X.eval z := rfl

end CrossZero.QuadField
