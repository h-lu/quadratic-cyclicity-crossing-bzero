module

public import CrossZero.Projection

@[expose] public section

/-! Some calculus for orders on a real interval, without analyticity. -/

noncomputable section
open Set Filter Topology Asymptotics
namespace CrossZero

variable {x : ℝ} {f g : ℝ → ℝ}

lemma zeroOrder_eq_zero : zeroOrder f x = 0 ↔ f x ≠ 0 := by
  constructor
  · intro h e
    have hh := one_le_zeroOrder.mpr e
    rw [h] at hh
    exact not_le_of_gt zero_lt_one hh
  · intro h
    have hn : iteratedDeriv 0 f x ≠ 0 := by simpa using h
    simpa using zeroOrder_le hn

lemma SmoothNear.derivative (h : SmoothNear f x) : SmoothNear (deriv f) x := by
  filter_upwards [h] with t ht
  have hf : ContDiffAt ℝ (⊤ : ℕ∞) (fderiv ℝ f) t := ht.fderiv_right (by simp)
  exact hf.clm_apply (contDiffAt_const (c := (1:ℝ)))

lemma SmoothNear.mono (hf : SmoothNear f x) (hg : SmoothNear g x) (h : g =O[𝓝 x] f) :
    zeroOrder f x ≤ zeroOrder g x := by
  rw [← zeroOrder_shift f x,← zeroOrder_shift g x]
  apply ENat.forall_natCast_le_iff_le.mp
  rintro (_|n)
  · simp
  rw [hf.shift.order_iff n,hg.shift.order_iff n]
  have ht : Tendsto (fun t => x+t) (𝓝 0) (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).add (tendsto_id (x := 𝓝 (0:ℝ)))
  exact (h.comp_tendsto ht).trans_isLittleO

lemma mul_bigO_right {a : ℝ → ℝ} (ha : ContinuousAt a x) (f : ℝ → ℝ) :
    (fun t => a t * f t) =O[𝓝 x] f := by
  have h := (isBigO_const_of_tendsto ha.tendsto (one_ne_zero : (1:ℝ) ≠ 0)).mul
    (isBigO_refl f (𝓝 x))
  simpa only [one_mul] using h

lemma zeroOrder_unit {a : ℝ → ℝ} (hf : SmoothNear f x) (hg : SmoothNear g x)
    (ha : ContinuousAt a x) (hne : a x ≠ 0)
    (he : ∀ᶠ t in 𝓝 x, g t = a t * f t) : zeroOrder g x = zeroOrder f x := by
  have hinv : ∀ᶠ t in 𝓝 x, f t = (a t)⁻¹ * g t := by
    filter_upwards [he,ha.eventually_ne hne] with t ht ht'
    rw [ht,inv_mul_cancel_left₀ ht']
  exact le_antisymm (hg.mono hf ((mul_bigO_right (ha.inv₀ hne) g).congr' (hinv.mono fun _ h => h.symm) .rfl))
    (hf.mono hg ((mul_bigO_right ha f).congr' (he.mono fun _ h => h.symm) .rfl))

lemma zeroOrder_log {R : ℝ → ℝ} (hR : SmoothNear R x) (hp : 0 < R x) :
    zeroOrder (fun t => Real.log (R t)) x = zeroOrder (fun t => R t - 1) x := by
  have hlog : SmoothNear (fun t => Real.log (R t)) x := by
    filter_upwards [hR,hR.here.continuousAt.eventually_ne hp.ne'] with t ht hne
    exact ht.log hne
  have hsub : SmoothNear (fun t => R t - 1) x :=
    Filter.Eventually.mono hR fun _ ht => ht.sub contDiffAt_const
  by_cases h : R x = 1
  · have ht : Tendsto R (𝓝 x) (𝓝 1) := h ▸ hR.here.continuousAt.tendsto
    have hl : Tendsto (fun t => Real.log (R t)) (𝓝 x) (𝓝 0) := by
      simpa [h] using hlog.here.continuousAt.tendsto
    have h₁ : (fun t => Real.log (R t)) =O[𝓝 x] (fun t => R t - 1) := by
      simpa only [Real.log_one,sub_zero,Function.comp_def] using
        (Real.hasDerivAt_log one_ne_zero).isBigO_sub.comp_tendsto ht
    have h₂ : (fun t => R t - 1) =O[𝓝 x] (fun t => Real.log (R t)) := by
      have he := (Real.hasDerivAt_exp 0).isBigO_sub.comp_tendsto hl
      simp only [Real.exp_zero,sub_zero,Function.comp_def] at he
      refine he.congr' ?_ .rfl
      filter_upwards [hR.here.continuousAt.eventually (lt_mem_nhds hp)] with t ht'
      rw [Real.exp_log ht']
    exact le_antisymm (hlog.mono hsub h₂) (hsub.mono hlog h₁)
  · have hne : Real.log (R x) ≠ 0 := fun e => h (by rw [← Real.exp_log hp,e,Real.exp_zero])
    rw [(zeroOrder_eq_zero (x := x) (f := fun t => Real.log (R t))).mpr hne,
      (zeroOrder_eq_zero (x := x) (f := fun t => R t - 1)).mpr (sub_ne_zero.mpr h)]

end CrossZero
