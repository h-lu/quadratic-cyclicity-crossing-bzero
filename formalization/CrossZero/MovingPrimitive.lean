module

public import CrossZero.ActionVariable

@[expose] public section

/-! Parameter-dependent primitives over an interval of arbitrary
finite length. The integrand only has to be smooth at the points
of the limiting interval. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped unitInterval ContDiff
namespace CrossZero.Saddle
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {p : P} {n : ℕ} {a : ℝ}

lemma mean_local {g : P × ℝ → ℝ}
    (hg : ∀ s ∈ uIcc 0 a, ContDiffAt ℝ n g (p,s)) :
    ContDiffAt ℝ n (integralMean g) (p,a) := by
  let z : C(I,ℝ) := ⟨fun t => (t:ℝ), by fun_prop⟩
  let L : P × ℝ → P × C(I,ℝ) := fun x => (x.1,x.2 • z)
  have ht : ContDiffAt ℝ n L (p,a) := by unfold L;fun_prop
  have hh (t : I) : ContDiffAt ℝ n g (p,(a • z) t) := by
    apply hg
    change a*(t:ℝ) ∈ uIcc (0:ℝ) a
    rcases le_total 0 a with h|h
    · rw [uIcc_of_le h]
      exact ⟨mul_nonneg h t.2.1,mul_le_of_le_one_right h t.2.2⟩
    · rw [uIcc_of_ge h]
      exact ⟨by nlinarith [mul_le_mul_of_nonpos_left t.2.2 h],
        mul_nonpos_of_nonpos_of_nonneg h t.2.1⟩
  have hn := nemytskiiMap_eventuallyEq_of_continuous (f := g) (lam₀ := p) (u₀ := a • z)
    fun t => contDiffAt_zero.mp ((hh t).of_le (by simp))
  have hN : ContDiffAt ℝ n (nemytskiiMap g) (L (p,a)) :=
    contDiffAt_nemytskii_nat n _ g _ _ hh hn
  let A := (evalCLM (1:I) (E := ℝ)).comp (average 0 le_rfl)
  have hA := A.contDiff.contDiffAt.comp (p,a) (hN.comp _ ht)
  apply hA.congr_of_eventuallyEq
  filter_upwards [ht.continuousAt.eventually hn] with x hx
  change (∫ s in (0:ℝ)..1, g (x.1,s*x.2)) =
    average 0 le_rfl (nemytskiiMap g (L x)) 1
  rw [average_apply]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le zero_le_one] at hs
  simp [hx,L,z,coe_clip hs,mul_comm]

lemma primitive_local {g : P × ℝ → ℝ}
    (hg : ∀ s ∈ uIcc 0 a, ContDiffAt ℝ n g (p,s)) :
    ContDiffAt ℝ n (fun x : P × ℝ => ∫ s in (0:ℝ)..x.2, g (x.1,s)) (p,a) := by
  exact (contDiffAt_snd.mul (mean_local hg)).congr_of_eventuallyEq
    (Eventually.of_forall fun x => (integralMean_mul _ x).symm)

end CrossZero.Saddle
