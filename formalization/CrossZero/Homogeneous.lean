module

public import CrossZero.VariablePower

@[expose] public section

/-! Vanishing of a homogeneous factor compensates for a rescaled argument. -/
noncomputable section
open Filter Topology
open scoped ContDiff
namespace CrossZero.Saddle

variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Cone (P : Type) := P × ℝ × ℝ

def proj (x : Cone P) : P × ℝ := (x.1,x.2.2 / x.2.1)
def homogenize (k : ℕ) (f : P × ℝ → E) (x : Cone P) : E := x.2.1^k • f (proj x)
def dx : Cone P →L[ℝ] P := ContinuousLinearMap.fst ℝ P (ℝ × ℝ)
def dr : Cone P →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
  (ContinuousLinearMap.snd ℝ P (ℝ × ℝ))
def dt : Cone P →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
  (ContinuousLinearMap.snd ℝ P (ℝ × ℝ))

def tensor (x : Cone P) : Cone P →L[ℝ] P × ℝ :=
  x.2.1^2 • (dx.prod 0) + x.2.1 • (ContinuousLinearMap.prod 0 dt)
    - x.2.2 • (ContinuousLinearMap.prod 0 dr)

lemma tensorC {n : ℕ∞ω} : ContDiff ℝ n (tensor (P := P)) := by
  unfold tensor
  fun_prop

lemma proj_deriv (x : Cone P) (hr : x.2.1 ≠ 0) :
    DifferentiableAt ℝ proj x ∧ x.2.1^2 • fderiv ℝ proj x = tensor x := by
  let v := fun z : Cone P => z.2.2 / z.2.1
  have hv : DifferentiableAt ℝ v x := by unfold v; fun_prop (disch := exact hr)
  have hx : HasFDerivAt proj (dx.prod (fderiv ℝ v x)) x :=
    (dx.hasFDerivAt (x := x)).prodMk hv.hasFDerivAt
  have he : (v * fun z : Cone P => z.2.1) =ᶠ[𝓝 x] fun z => z.2.2 := by
    filter_upwards [(show ContinuousAt (fun z : Cone P => z.2.1) x by fun_prop).eventually_ne hr]
      with z hz
    exact div_mul_cancel₀ _ hz
  have he' := (hv.hasFDerivAt.mul (dr.hasFDerivAt (x := x))).unique
    ((dt.hasFDerivAt (x := x)).congr_of_eventuallyEq he)
  refine ⟨hx.differentiableAt, ?_⟩
  rw [hx.fderiv]
  apply ContinuousLinearMap.ext
  intro w
  have hw := DFunLike.congr_fun he' w
  simp [dr,dt,v] at hw
  ext
  · simp [tensor,dx,dr,dt]
  · simp [tensor,dx,dr,dt]
    field_simp at hw
    linarith

omit [NormedSpace ℝ P] in
lemma homogeneous_zero {f : P × ℝ → E} (hs : HasCompactSupport f) (hc : Continuous f)
    {k : ℕ} (hk : 0 < k) {x : Cone P} (hx : x.2.1 = 0) :
    Tendsto (homogenize k f) (𝓝 x) (𝓝 0) := by
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuous hc
  have ht : ContinuousAt (fun z : Cone P => ‖z.2.1^k‖*C) x := by fun_prop
  have hz : ‖x.2.1^k‖ * C = 0 := by simp [hx,hk.ne']
  refine squeeze_zero_norm' (Eventually.of_forall ?_) (hz ▸ ht.tendsto :
    Tendsto (fun z : Cone P => ‖z.2.1^k‖*C) (𝓝 x) (𝓝 0))
  intro z
  rw [homogenize,norm_smul]
  exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)

omit [NormedSpace ℝ P] in
lemma homogeneous_cont {f : P × ℝ → E} (hs : HasCompactSupport f) (hc : Continuous f)
    {k : ℕ} (hk : 0 < k) : Continuous (homogenize k f) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x.2.1 = 0
  · have he : homogenize k f x = 0 := by simp [homogenize,hx,hk.ne']
    rw [ContinuousAt,he]
    exact homogeneous_zero hs hc hk hx
  unfold homogenize proj
  fun_prop (disch := exact hx)

def homogeneousD (k : ℕ) (f : P × ℝ → E) (x : Cone P) : Cone P →L[ℝ] E :=
  (homogenize k (fderiv ℝ f) x).comp (tensor x) +
    dr.smulRight (((k+2:ℕ):ℝ) • homogenize (k+1) f x)

theorem homogeneous_deriv {f : P × ℝ → E} (hs : HasCompactSupport f)
    (hc : Differentiable ℝ f) {k : ℕ} (hk : 0 < k) (x : Cone P) :
    HasFDerivAt (homogenize (k+2) f) (homogeneousD k f x) x := by
  by_cases hx : x.2.1 = 0
  · have he : homogeneousD k f x = 0 := by
      simp [homogeneousD,homogenize,hx,hk.ne']
    rw [he]
    apply (flat_product (a := fun z : Cone P => z.2.1) (by fun_prop) hx
      (homogeneous_zero hs hc.continuous (Nat.succ_pos k) hx)).congr_of_eventuallyEq
    exact Eventually.of_forall fun z => by
      simp only [homogenize,smul_smul,pow_succ, mul_comm (z.2.1)]
  obtain ⟨hd,hD⟩ := proj_deriv x hx
  have hf' := (hc _).hasFDerivAt.comp x hd.hasFDerivAt
  have hr : HasFDerivAt (fun z : Cone P => z.2.1) dr x := (dr (P := P)).hasFDerivAt
  apply ((hr.pow (k+2)).smul hf').congr_fderiv
  apply ContinuousLinearMap.ext
  intro w
  have he : (tensor x) w = x.2.1^2 • fderiv ℝ proj x w := by
    rw [← hD]; rfl
  simp only [homogeneousD,homogenize,add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply,smul_apply,he,map_smul,
    nsmul_eq_mul,Function.comp_apply,smul_smul]
  rw [pow_add,show k+2-1 = k+1 by omega]
  congr 2 <;> simp [smul_eq_mul,mul_comm]

theorem homogeneous_smooth {n k : ℕ} (hk : 2*n < k) {f : P × ℝ → E}
    (hs : HasCompactSupport f) (hc : ContDiff ℝ n f) :
    ContDiff ℝ n (homogenize k f) := by
  induction n generalizing E k with
  | zero => exact contDiff_zero.mpr (homogeneous_cont hs hc.continuous (by omega))
  | succ n ih =>
    obtain ⟨k,rfl⟩ : ∃ j, k = j+2 := ⟨k-2, by omega⟩
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv] at hc
    rw [Nat.cast_succ,contDiff_succ_iff_hasFDerivAt]
    refine ⟨homogeneousD k f, ?_, homogeneous_deriv hs hc.1 (by omega)⟩
    have hf : ContDiff ℝ n f := (contDiff_succ_iff_fderiv.mpr hc).of_le (by simp)
    have h1 := ih (k := k) (by omega) (hs.fderiv ℝ) hc.2.2
    have h2 := ih (k := k+1) (by omega) hs hf
    exact (h1.clm_comp tensorC).add (contDiff_const.smulRight (contDiff_const.smul h2))

end CrossZero.Saddle
