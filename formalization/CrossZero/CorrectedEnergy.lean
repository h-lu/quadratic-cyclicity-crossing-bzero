module

public import CrossZero.Abelian
public import CrossZero.FirstVariation

@[expose] public section

/-! An exact, polynomial-in-the-perturbation identity before taking
any derivative of the two arrival maps. -/
noncomputable section
open Set Filter Topology Real
namespace CrossZero.Melnikov

/-- λ scales the entire perturbation in the original coefficients. -/
def perturb (S α b δ a₀ : ℝ) : Params := (0,-c S,a₀*α,a₀*b,a₀*δ)
def damp (α b δ r : ℝ) := b + α*r - δ/r

@[simp] lemma perturb_zero (S α b δ : ℝ) : perturb S α b δ 0 = ref S := by
  simp [perturb,ref]

theorem perturb_smooth (S α b δ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (perturb S α b δ) := by unfold perturb; fun_prop

theorem damp_cont (α b δ : ℝ) : ContinuousOn (damp α b δ) (Ioi 0) := by
  unfold damp
  refine continuousOn_const.add (continuousOn_const.mul continuousOn_id) |>.sub ?_
  exact continuousOn_const.div continuousOn_id (fun _ h => ne_of_gt h)

theorem perturb_eval (S α b δ a : ℝ) (z : Plane) :
    (perturb S α b δ a).field.eval z =
      (force S (q z) + a*(b+α*q z)*z.1,z.1 * q z + a*δ) := by
  simp [Params.field,perturb,Params.B,Params.k,Params.α,Params.b,Params.δ,force]
  left
  ring

def correction (S Q σ α b δ a : ℝ) (z : Plane) :=
  E S z + (a*δ) * (z.1 / q z) + (a*σ) * prim S (V S Q) (damp α b δ) (q z)

def residual (S Q σ α b δ a : ℝ) (z : Plane) :=
  damp α b δ (q z) * (z.1 + a*δ / q z) * (σ*z.1 + width S (V S Q) (q z))

variable {S Q σ α b δ a t : ℝ} {γ : ℝ → Plane}

set_option maxHeartbeats 800000 in
theorem correction_deriv (hσ : σ^2 = 1)
    (hd : HasDerivAt γ ((σ • (perturb S α b δ a).field).eval (γ t)) t)
    (hq : 0 < q (γ t)) :
    HasDerivAt (correction S Q σ α b δ a ∘ γ)
      (a * residual S Q σ α b δ a (γ t)) t := by
  have hx := deriv_x hd
  have hr : HasDerivAt (fun u => q (γ u)) ((σ • (perturb S α b δ a).field).eval (γ t)).2 t :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd).const_add 1
  rw [QuadField.eval_smul,perturb_eval] at hx hr
  have hE := ((hx.pow 2).div_const 2).add ((V_deriv S hq).comp t hr)
  have hp := (prim_deriv S (V S Q) (damp_cont α b δ) hq).comp t hr
  refine ((hE.add ((hx.div hr hq.ne').const_mul (a*δ))).add
    (hp.const_mul (a*σ))).congr_deriv ?_
  simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,residual,density]
  rw [show a * σ * (damp α b δ (q (γ t)) * width S (V S Q) (q (γ t)) / q (γ t) *
      (σ * ((γ t).1 * q (γ t) + a * δ))) =
    a * (damp α b δ (q (γ t)) * width S (V S Q) (q (γ t)) / q (γ t) *
      ((γ t).1 * q (γ t) + a * δ)) by
      linear_combination a * (damp α b δ (q (γ t)) * width S (V S Q) (q (γ t)) / q (γ t)) *
        ((γ t).1 * q (γ t) + a * δ) * hσ]
  unfold damp
  norm_num
  field_simp
  ring

theorem residual_zero (hQ : 64 ≤ Q) (hu : Q < S) (hσ : σ^2 = 1) {T : ℝ} (ht : 0 < T)
    (hd : Segment (σ • (ref S).field) γ T) (hz : γ 0 = upperTurn 0 Q)
    (hn : ∀ t ∈ Ioo 0 T, ¬Bottom (γ t)) (t) (hs : t ∈ Icc 0 T) (α b δ : ℝ) :
    Tendsto (fun v : ℝ × Plane => residual S Q σ α b δ v.1 v.2)
      (𝓝 (0,γ t)) (𝓝 0) := by
  have hp := level_pos (level_traps hQ hu hd hz t hs)
  have hc : ContinuousAt (fun v : ℝ × Plane => residual S Q σ α b δ v.1 v.2) (0,γ t) := by
    unfold residual
    have hr : ContinuousAt (fun v : ℝ × Plane => q v.2) (0,γ t) := by fun_prop
    have hw : ContinuousAt (fun v : ℝ × Plane => width S (V S Q) (q v.2)) (0,γ t) :=
      (width_continuous hp S (V S Q)).tendsto.comp hr
    have hdamp : ContinuousAt (fun v : ℝ × Plane => damp α b δ (q v.2)) (0,γ t) :=
      ((damp_cont α b δ).continuousAt (Ioi_mem_nhds hp)).tendsto.comp hr
    have hx : ContinuousAt (fun v : ℝ × Plane => v.2.1) (0,γ t) := by fun_prop
    exact (hdamp.mul (hx.add ((continuousAt_fst.mul continuousAt_const).div hr hp.ne'))).mul
      ((continuousAt_const.mul hx).add hw)
  have he : residual S Q σ α b δ 0 (γ t) = 0 := by
    rw [residual,signed_width hQ hu hσ ht hd hz hn t hs,mul_zero]
  have h := hc.tendsto
  simp only [he] at h
  exact h

end CrossZero.Melnikov
