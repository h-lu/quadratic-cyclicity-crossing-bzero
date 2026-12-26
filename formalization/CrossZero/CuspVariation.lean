module

public import CrossZero.CuspGoal

@[expose] public section

/-! Tangents in the two free coefficients, in the normalization before
bottom rescaling. The drift component is allowed to tend to zero. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Cusp
open Horizontal Saddle
variable {K : Set BasePoint} {n N : ℕ} {b : Chart K (n+1)} {W : Weight b (N+1)}
  {p : Settings} {x : BasePoint} {c a k θ l r u v y : ℝ}

def direction (θ : ℝ) : Settings := ((0,0),(0,1),(0,θ))
def shift (p : Settings) (θ t : ℝ) : Settings := p + t • direction θ

@[simp] lemma shift_zero (p : Settings) (θ : ℝ) : shift p θ 0 = p := by simp [shift]
@[simp] lemma shift_m (p : Settings) (θ t : ℝ) : (shift p θ t).m = p.m := by
  simp [shift,direction,Settings.m]
@[simp] lemma shift_b (p : Settings) (θ t : ℝ) : (shift p θ t).b = p.b+t := by
  simp [shift,direction,Settings.b]
@[simp] lemma shift_δ (p : Settings) (θ t : ℝ) : (shift p θ t).δ = p.δ+t*θ := rfl
@[simp] lemma shift_g (p : Settings) (θ t : ℝ) : (shift p θ t).g = p.g := by
  simp [shift,direction,Settings.g]
@[simp] lemma shift_flip (p : Settings) (θ t : ℝ) : (shift p θ t).flip = shift p.flip θ (-t) := by
  simp [shift,direction,Settings.flip,Settings.m,Settings.a,Settings.k,
    Settings.b,Settings.g,Settings.δ,add_comm]

@[fun_prop] lemma direction_c {j : ℕ∞ω} : ContDiff ℝ j direction := by unfold direction;fun_prop
@[fun_prop] lemma direction_cont : Continuous direction := (direction_c (j := 1)).continuous
@[fun_prop] lemma shift_c {j : ℕ∞ω} : ContDiff ℝ j (shift p θ) := by unfold shift;fun_prop
@[fun_prop] lemma shift_cont : Continuous (shift p θ) := (shift_c (j := 1)).continuous

lemma shift_deriv (p : Settings) (θ t : ℝ) : HasDerivAt (shift p θ) (direction θ) t := by
  exact (((hasDerivAt_id' t).smul_const (direction θ)).const_add p).congr_deriv (one_smul _ _)

lemma ray_shift (p : Settings) (θ t u : ℝ) :
    ray (shift p θ t) u = (shift p θ t,(ray p u).2) := by simp [ray]

lemma ray_deriv (p : Settings) (θ t u : ℝ) :
    HasDerivAt (fun s => ray (shift p θ s) u) (direction θ,0) t := by
  simpa only [ray_shift] using (shift_deriv p θ t).prodMk (hasDerivAt_const t (ray p u).2)

def tang (F : BasePoint → ℝ) (θ : ℝ) (x : BasePoint) := fderiv ℝ F x (direction θ,0)

lemma tang_cont {F : BasePoint → ℝ} (h : ContDiff ℝ 1 F) :
    Continuous (fun z : ℝ × BasePoint => tang F z.1 z.2) := by
  exact ((h.continuous_fderiv one_ne_zero).comp continuous_snd).clm_apply
    ((direction_cont.comp continuous_fst).prodMk continuous_const)

lemma tang_law {F : BasePoint → ℝ} (h : ContDiff ℝ 1 F) (p : Settings) (θ t u : ℝ) :
    HasDerivAt (fun s => F (ray (shift p θ s) u))
      (tang F θ (ray (shift p θ t) u)) t :=
  ((h.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t (ray_deriv p θ t u))

def numeratorCorrection (b : Chart K (n+1)) (c : ℝ) (x : BasePoint) :=
  c^3*(x.1.m+x.u)*decayFactor b.A (c,x)

lemma pure_c (b : Chart K (n+1)) (c : ℝ) : ContDiff ℝ 1 (b.pureCorrection c) := by
  have h : ContDiff ℝ 1 (piFactor b.A) :=
    (piFactor_c b.coefficients.smooth).of_le (by norm_cast; omega)
  unfold Chart.pureCorrection Settings.m BasePoint.u
  fun_prop

lemma correction_c (b : Chart K (n+1)) (c : ℝ) :
    ContDiff ℝ 1 (numeratorCorrection b c) := by
  have h : ContDiff ℝ 1 (decayFactor b.A) :=
    (decayFactor_c b.coefficients.smooth).of_le (by norm_cast; omega)
  unfold numeratorCorrection Settings.m BasePoint.u
  fun_prop

def coeffD (F : BasePoint → ℝ) (θ : ℝ) (x : BasePoint) :=
  θ*F x+x.1.δ*tang F θ x

lemma coeffD_cont {F : BasePoint → ℝ} (h : ContDiff ℝ 1 F) :
    Continuous (fun z : ℝ × BasePoint => coeffD F z.1 z.2) :=
  (continuous_fst.mul (h.continuous.comp continuous_snd)).add
    (continuous_snd.fst.snd.snd.snd.mul (tang_cont h))

lemma coeffD_law {F : BasePoint → ℝ} (h : ContDiff ℝ 1 F) (p : Settings) (θ t u : ℝ) :
    HasDerivAt (fun s => (shift p θ s).δ*F (ray (shift p θ s) u))
      (coeffD F θ (ray (shift p θ t) u)) t := by
  have hh : HasDerivAt (fun s => (shift p θ s).δ) θ t := by
    exact (((hasDerivAt_id' t).mul_const θ).const_add p.δ).congr_deriv (one_mul _)
  exact hh.mul (tang_law h p θ t u)

end CrossZero.Cusp
