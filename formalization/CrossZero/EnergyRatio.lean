module

public import CrossZero.EnergyGap

@[expose] public section

/-! The normalized comparison S₁ has strictly positive derivative,
including on the symmetric face. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc
variable {a k e : ℝ}

lemma gap_nonneg (a k : ℝ) (he : 0 < e) : 0 ≤ gap a k e := by
  have hp (t : ℝ) (ht : 0 < t) : 0 ≤ gap t k e := by
    have hh := energy_strict he (by linarith : -t < t) k
    exact (pos_of_mul_pos_right (by rw [gap_eq];exact sub_pos.mpr hh : 0 < t*gap t k e) ht.le).le
  rcases lt_trichotomy a 0 with ha|rfl|ha
  · have hh := energy_strict he (by linarith : a < -a) k
    exact (pos_of_mul_neg_right (by rw [gap_eq];exact sub_neg.mpr hh : a*gap a k e < 0) ha.le).le
  · have hc : ContinuousAt (fun t => gap t k e) 0 :=
      (gap_c 0 k he 0).continuousAt.comp (f := fun t => ((t,k),e)) (by fun_prop)
    exact ge_of_tendsto (hc.tendsto.mono_left nhdsWithin_le_nhds : Tendsto _
      (𝓝[>] (0:ℝ)) _) (by filter_upwards [self_mem_nhdsWithin] with t ht;exact hp t ht)
  · exact hp a ha

lemma gap_pos (a k : ℝ) (he : 0 < e) : 0 < gap a k e := by
  apply (gap_nonneg a k he).lt_of_ne
  intro hz
  have h : IsLocalMin (gap a k) e := by
    filter_upwards [lt_mem_nhds he] with t ht
    exact hz ▸ gap_nonneg a k ht
  have hn := h.hasDerivAt_eq_zero (gap_ode a k he)
  rw [gapRate,← hz,mul_zero,_root_.sub_zero] at hn
  exact (add_pos (pow_pos (energy_pos (-a) k he) 2) (pow_pos (energy_pos a k he) 2)).ne' hn

def S₁ (a k e : ℝ) :=
  (1-gap a k e)/(k+atEnergy (-a) k e*atEnergy a k e)

lemma S₁_mul (a k e : ℝ) :
    a*S₁ a k e = (a-atEnergy (-a) k e+atEnergy a k e)/(k+atEnergy (-a) k e*atEnergy a k e) := by
  rw [S₁,← mul_div_assoc,mul_sub,mul_one,gap_eq,sub_sub_eq_add_sub]
  ring

lemma S₁_smooth (a k : ℝ) (he : 0 < e) (n : ℕ) :
    ContDiffAt ℝ (n+1:ℕ) (fun x : Plane × ℝ => S₁ x.1.1 x.1.2 x.2) ((a,k),e) := by
  have hr := (energy_smooth (-a) k he n).comp ((a,k),e)
    (f := fun x : Plane × ℝ => ((-x.1.1,x.1.2),x.2))
    ((contDiffAt_fst.fst.neg.prodMk contDiffAt_fst.snd).prodMk contDiffAt_snd)
  exact (contDiffAt_const.sub (gap_c a k he n)).div (contDiffAt_fst.snd.add
    (hr.mul (energy_smooth a k he n))) (product_pos a k he).ne'

lemma ratio_algebra {l r g : ℝ} (he : a*g=r-l) :
    -gapRate k r l g * (k+r*l) - (1-g)*(-r*cubic (-a) k r*l + r*(-l*cubic a k l)) =
      g*cubic (-a) k r*cubic a k l := by
  unfold gapRate cubic
  linear_combination (a*l*r-k*l+k*r)*he

theorem S₁_deriv (a k : ℝ) (he : 0 < e) :
    HasDerivAt (S₁ a k) (gap a k e*cubic (-a) k (atEnergy (-a) k e)*cubic a k (atEnergy a k e)/
      (k+atEnergy (-a) k e*atEnergy a k e)^2) e := by
  have hd := ((gap_ode a k he).const_sub 1).div
    (((energy_ode (-a) k he).mul (energy_ode a k he)).const_add k) (product_pos a k he).ne'
  exact hd.congr_deriv (congrArg (· / _) (ratio_algebra (k := k) (gap_eq a k e)))

theorem S₁_positive_deriv (a k : ℝ) (he : 0 < e) : 0 < deriv (S₁ a k) e := by
  rw [(S₁_deriv a k he).deriv]
  exact div_pos (mul_pos (mul_pos (gap_pos a k he) (cubic_pos _ _ he)) (cubic_pos _ _ he))
    (pow_pos (product_pos a k he) _)

theorem S₁_strict (a k : ℝ) : StrictMonoOn (S₁ a k) (Ioi 0) :=
  strictMonoOn_of_deriv_pos (convex_Ioi _) (fun _ h =>
    (S₁_deriv a k h).continuousAt.continuousWithinAt)
    (fun _ h => S₁_positive_deriv a k (interior_subset h))

end CrossZero.UpperArc
