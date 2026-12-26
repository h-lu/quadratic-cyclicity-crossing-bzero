module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import CrossZero.Reuse.Flow
public import Mathlib.Topology.UnitInterval

@[expose] public section

/-! The regular inverse for the scalar Euler equation at a singular endpoint. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped unitInterval ContDiff
namespace CrossZero.Saddle

def clip (s : ℝ) : I := clampIcc _ _ zero_le_one s

@[fun_prop] lemma continuous_clip : Continuous clip :=
  continuous_clampIcc _ _ zero_le_one

@[simp] lemma clip_coe (s : I) : clip (s : ℝ) = s :=
  Subtype.ext (clampIcc_of_mem _ s.property)

lemma coe_clip {s : ℝ} (hs : s ∈ I) : (clip s : ℝ) = s :=
  congrArg Subtype.val (clip_coe ⟨s, hs⟩)

def scale (t : I) (z : C(I, ℝ)) : C(I, ℝ) :=
  ⟨fun s => z (s*t), by fun_prop⟩

lemma norm_scale (t : I) (z : C(I, ℝ)) : ‖scale t z‖ ≤ ‖z‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun s => z.norm_coe_le_norm (s*t)

def average (a : ℝ) (ha : 0 ≤ a) : C(I, ℝ) →L[ℝ] C(I, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun z =>
        ⟨fun t => ∫ s in (0:ℝ)..1, s^a * z (clip s * t),
          intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            (f := fun t : I => fun s : ℝ => s^a * z (clip s * t))
            (by
              unfold Function.uncurry
              exact (continuous_snd.rpow_const (fun _ => Or.inr ha)).mul
                (z.continuous.comp ((continuous_clip.comp continuous_snd).mul continuous_fst))) _ _⟩
      map_add' := by
        intro z w
        apply ContinuousMap.ext
        intro t
        change (∫ s in (0:ℝ)..1, s^a * (z (clip s * t) + w (clip s * t))) = _ + _
        simp_rw [mul_add]
        have hi (u : C(I, ℝ)) :
            IntervalIntegrable (fun s : ℝ => s^a * u (clip s * t)) volume 0 1 :=
          ((Real.continuous_rpow_const ha).mul
            (u.continuous.comp (continuous_clip.mul continuous_const))).intervalIntegrable _ _
        exact intervalIntegral.integral_add (hi z) (hi w)
      map_smul' := by
        intro c z
        apply ContinuousMap.ext
        intro t
        change (∫ s in (0:ℝ)..1, s^a * (c * z (clip s * t))) =
          c * ∫ s in (0:ℝ)..1, s^a * z (clip s * t)
        simp_rw [mul_left_comm _ c, intervalIntegral.integral_const_mul] }
    1
    (by
      intro z
      rw [one_mul]
      refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun t => ?_
      change ‖∫ s in (0:ℝ)..1, s^a * z (clip s * t)‖ ≤ ‖z‖
      have he : ‖z‖ * |(1:ℝ)-0| = ‖z‖ := by simp
      refine le_trans (intervalIntegral.norm_integral_le_of_norm_le_const ?_) he.le
      intro s hs
      rw [uIoc_of_le zero_le_one] at hs
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hs.1.le _)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (Real.rpow_le_one hs.1.le hs.2 ha)).trans
        (z.norm_coe_le_norm _))

lemma average_apply {a : ℝ} (ha : 0 ≤ a) (z : C(I, ℝ)) (t : I) :
    average a ha z t = ∫ s in (0:ℝ)..1, s^a * z (clip s * t) := rfl

lemma average_scale {a : ℝ} (ha : 0 ≤ a) (t : I) (z : C(I, ℝ)) :
    average a ha (scale t z) = scale t (average a ha z) := by
  ext v
  change (∫ s in (0:ℝ)..1, s^a * z (clip s * v * t)) =
    ∫ s in (0:ℝ)..1, s^a * z (clip s * (v * t))
  simp_rw [mul_assoc]

lemma average_integral {a : ℝ} (ha : 0 ≤ a) (z : C(I, ℝ)) (t : I) :
    (t:ℝ)^(a+1) * average a ha z t = ∫ s in (0:ℝ)..t, s^a * z (clip s) := by
  rcases t.property.1.eq_or_lt with h|h
  · rw [← h, Real.zero_rpow (by linarith : a+1 ≠ 0)]
    simp
  have e := intervalIntegral.integral_comp_mul_right (a := 0) (b := 1)
    (fun s : ℝ => s^a * z (clip s)) h.ne'
  simp only [zero_mul, one_mul, smul_eq_mul] at e
  rw [← mul_inv_cancel_left₀ h.ne' (∫ s in (0:ℝ)..t, s^a * z (clip s)), ← e,
      Real.rpow_add h, Real.rpow_one, mul_comm _ (t:ℝ), mul_assoc, average_apply,
      ← intervalIntegral.integral_const_mul]
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le zero_le_one] at hs
  have hu : clip (s*(t:ℝ)) = clip s*t := by
    apply Subtype.ext
    rw [coe_clip (unitInterval.mul_mem hs t.property)]
    exact congrArg (· * (t:ℝ)) (coe_clip hs).symm
  dsimp only
  rw [Real.mul_rpow hs.1 h.le, hu]
  ring

lemma average_derivative {a : ℝ} (ha : 0 ≤ a) (z : C(I, ℝ))
    {y : ℝ → ℝ} {d : ℝ} (hy : HasDerivAt y d 1)
    (he : ∀ t : I, y t = average a ha z t) :
    (a+1) * y 1 + d = z 1 := by
  have hi : Continuous fun s : ℝ => s^a * z (clip s) :=
    (Real.continuous_rpow_const ha).mul (z.continuous.comp continuous_clip)
  have hd := intervalIntegral.integral_hasDerivAt_right (hi.intervalIntegrable 0 1)
    (hi.stronglyMeasurableAtFilter _ _) hi.continuousAt
  have ht := ((hasDerivAt_id' (1:ℝ)).rpow_const (p := a+1) (Or.inl one_ne_zero)).mul hy
  have hv : HasDerivWithinAt (fun t => (t:ℝ)^(a+1)*y t)
      ((1:ℝ)^a * z (clip 1)) I 1 := by
    apply hd.hasDerivWithinAt.congr
    · intro t ht'
      exact congrArg ((t:ℝ)^(a+1) * ·) (he ⟨t,ht'⟩) |>.trans (average_integral ha z ⟨t,ht'⟩)
    · exact (congrArg ((1:ℝ)^(a+1) * ·) (he 1)).trans (average_integral ha z 1)
  have hx := (ht.hasDerivWithinAt (s := I)).derivWithin
    (uniqueDiffOn_Icc zero_lt_one _ (right_mem_Icc.mpr zero_le_one))
  have he' := (hv.derivWithin (uniqueDiffOn_Icc zero_lt_one _ (right_mem_Icc.mpr zero_le_one))).symm.trans hx
  have hc : clip 1 = 1 := clip_coe 1
  simpa [hc] using he'.symm

end CrossZero.Saddle
