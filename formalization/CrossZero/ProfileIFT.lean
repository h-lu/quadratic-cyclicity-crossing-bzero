module

public import CrossZero.EulerKernel

@[expose] public section

/-! Parametric implicit equations on a fixed interval. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped unitInterval ContDiff
namespace CrossZero.Saddle

variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {n : ℕ} {p : P}

theorem fixedLocal (hn : 1 ≤ n) {F : P × E → E}
    (hf : ContDiffAt ℝ n F (p,0)) (he : F (p,0) = 0)
    (hd : HasFDerivAt (𝕜 := ℝ) (fun z => F (p,z)) 0 0) :
    ∃ S : P → E, S p = 0 ∧ ContDiffAt ℝ n S p ∧
      ∀ᶠ x in 𝓝 (p,(0:E)), F x = x.2 ↔ S x.1 = x.2 := by
  let Φ : P × E → E := fun x => x.2 - F x
  have hc : ContDiffAt ℝ n Φ (p,0) := contDiffAt_snd.sub hf
  have hn' : (1:ℕ∞ω) ≤ n := by exact_mod_cast hn
  have eq : Φ (p,0) = 0 := by simp [Φ, he]
  have hΦ : (fderiv ℝ Φ (p,0) ∘L ContinuousLinearMap.inr ℝ P E).IsInvertible := by
    have hi : HasFDerivAt (𝕜 := ℝ) (fun z : E => (p,z)) (ContinuousLinearMap.inr ℝ P E) 0 :=
      (hasFDerivAt_const (𝕜 := ℝ) p (0:E)).prodMk (hasFDerivAt_id _)
    have hx := (hc.differentiableAt (zero_lt_one.trans_le hn').ne').hasFDerivAt.comp (0:E) hi
    have hy := (hasFDerivAt_id (𝕜 := ℝ) (0:E)).sub hd
    rw [hx.unique hy, sub_zero]
    exact ContinuousLinearMap.isInvertible_equiv (f := ContinuousLinearEquiv.refl ℝ E)
  have hn0 := (zero_lt_one.trans_le hn').ne'
  refine ⟨hc.implicitFunction hn0 hΦ, hc.implicitFunction_apply_self hn0 hΦ,
    hc.contDiffAt_implicitFunction hn0 hΦ, ?_⟩
  filter_upwards [hc.eventually_apply_eq_iff_implicitFunction hn0 hΦ] with x h
  rw [← h, eq]
  exact eq_comm.trans sub_eq_zero.symm

def inputLine : ℝ × C(I,ℝ) →L[ℝ] C(I,ℝ × ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun u => ⟨fun t => (u.1 * (t:ℝ), u.2 t), by fun_prop⟩
      map_add' := by
        intro x y
        ext <;> simp [add_mul]
      map_smul' := by
        intro c x
        ext <;> simp [mul_assoc] }
    1 (by
      intro u
      rw [one_mul]
      refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun t => ?_
      change ‖(u.1 * (t:ℝ), u.2 t)‖ ≤ ‖u‖
      rw [Prod.norm_def, max_le_iff]
      refine ⟨?_, (u.2.norm_coe_le_norm t).trans (norm_snd_le u)⟩
      rw [norm_mul, Real.norm_eq_abs (t:ℝ), abs_of_nonneg t.property.1]
      exact (mul_le_of_le_one_right (norm_nonneg _) t.property.2).trans (norm_fst_le u))

def super (f : P × ℝ × ℝ → ℝ) (x : (P × ℝ) × C(I,ℝ)) : C(I,ℝ) :=
  nemytskiiMap f (x.1.1, inputLine (x.1.2,x.2))

omit [CompleteSpace P] in
theorem super_props (hn : 1 ≤ n) {f : P × ℝ × ℝ → ℝ}
    (hf : ContDiffAt ℝ n f (p,0,0)) (h0 : f (p,0,0) = 0)
    (hd : HasDerivAt (fun z => f (p,0,z)) 0 0) :
    ContDiffAt ℝ n (super f) ((p,0),0) ∧ super f ((p,0),0) = 0 ∧
    HasFDerivAt (𝕜 := ℝ) (fun z => super f ((p,0),z)) 0 0 ∧
    ∀ᶠ x in 𝓝 ((p,(0:ℝ)),(0:C(I,ℝ))), ∀ t : I,
      super f x t = f (x.1.1, x.1.2 * (t:ℝ), x.2 t) := by
  let g : (P × ℝ) × C(I,ℝ) → P × C(I,ℝ × ℝ) :=
    fun x => (x.1.1, inputLine (x.1.2,x.2))
  have eg : g ((p,0),0) = (p,0) :=
    Prod.ext rfl (map_zero inputLine)
  have hg : ContDiffAt ℝ n g ((p,0),0) := by unfold g; fun_prop
  have he : ∀ᶠ x in 𝓝 (p,(0:C(I,ℝ × ℝ))), ∀ t : I,
      nemytskiiMap f x t = f (x.1,x.2 t) := by
    apply nemytskiiMap_eventuallyEq_of_continuous
    intro t
    exact contDiffAt_zero.mp (hf.of_le (by simp))
  have hc : ContDiffAt ℝ n (super f) ((p,0),0) := by
    have hx := contDiffAt_nemytskii_nat n (nemytskiiMap f) f p (0:C(I,ℝ × ℝ))
      (fun _ => hf) he
    rw [← eg] at hx
    exact hx.comp _ hg
  have he' : ∀ᶠ x in 𝓝 ((p,(0:ℝ)),(0:C(I,ℝ))), ∀ t : I,
      super f x t = f (x.1.1, x.1.2 * (t:ℝ), x.2 t) :=
    (show Tendsto g _ (𝓝 (p,0)) by rw [← eg]; exact hg.continuousAt).eventually he
  refine ⟨hc, ContinuousMap.ext fun t => by
    rw [he'.self_of_nhds t]; simpa using h0, ?_, he'⟩
  let V := fun z : C(I,ℝ) => super f ((p,0),z)
  have hn' : (1:ℕ∞ω) ≤ n := by exact_mod_cast hn
  have hv : DifferentiableAt ℝ V 0 :=
    (hc.differentiableAt (zero_lt_one.trans_le hn').ne').comp _ (g := super f) (f := fun z => ((p,0),z)) (by fun_prop)
  have hz : fderiv ℝ V 0 = 0 := by
    apply ContinuousLinearMap.ext
    intro z
    apply ContinuousMap.ext
    intro t
    have hv' := (evalCLM t (E := ℝ)).hasFDerivAt.comp (0:C(I,ℝ)) hv.hasFDerivAt
    have hw : HasFDerivAt (𝕜 := ℝ) (fun w : C(I,ℝ) => V w t) 0 0 := by
      have hd' : HasFDerivAt (𝕜 := ℝ) (fun r => f (p,0,r)) 0 0 := by
        simpa using hd.hasFDerivAt
      have hh : HasFDerivAt (𝕜 := ℝ) (fun w : C(I,ℝ) => f (p,0,w t)) 0 0 := by
        simpa [Function.comp_def] using! hd'.comp (0:C(I,ℝ)) (evalCLM t (E := ℝ)).hasFDerivAt
      apply hh.congr_of_eventuallyEq
      have hg' : ContinuousAt (fun w : C(I,ℝ) => ((p,(0:ℝ)),w)) 0 := by fun_prop
      filter_upwards [hg'.eventually he'] with w hw
      simpa [V] using hw t
    exact DFunLike.congr_fun (hv'.unique hw) z
  exact hz ▸ hv.hasFDerivAt

end CrossZero.Saddle
