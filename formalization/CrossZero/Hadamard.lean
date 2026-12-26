module

public import CrossZero.CompactExtension
public import CrossZero.SaddleGraph

@[expose] public section

/-! Smooth division and a primitive along one coordinate. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped unitInterval ContDiff
namespace CrossZero.Saddle

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {p : P} {n : ℕ}

def integralMean (g : P × ℝ → ℝ) (x : P × ℝ) :=
  ∫ s in (0:ℝ)..1, g (x.1,s*x.2)

lemma integralMean_c {g : P × ℝ → ℝ} (hg : ContDiff ℝ n g) :
    ContDiffAt ℝ n (integralMean g) (p,0) := by
  let z : C(I,ℝ) := ⟨fun t => (t:ℝ), by fun_prop⟩
  let L : P × ℝ → P × C(I,ℝ) := fun x => (x.1,x.2 • z)
  have ht : ContDiffAt ℝ n L (p,0) := by unfold L; fun_prop
  have hn (x : P × C(I,ℝ)) (t : I) : nemytskiiMap g x t = g (x.1,x.2 t) := by
    have hc : Continuous (fun t : I => g (x.1,x.2 t)) :=
      hg.continuous.comp (continuous_const.prodMk x.2.continuous)
    simp [nemytskiiMap,hc]
  have hN : ContDiffAt ℝ n (nemytskiiMap g) (L (p,0)) :=
    contDiffAt_nemytskii_nat n _ g _ _ (fun _ => hg.contDiffAt)
      (Eventually.of_forall hn)
  let A := (evalCLM (1:I) (E := ℝ)).comp (average 0 le_rfl)
  have hA := A.contDiff.contDiffAt.comp (p,0) (hN.comp _ ht)
  apply hA.congr_of_eventuallyEq
  refine Eventually.of_forall fun x => ?_
  change (∫ s in (0:ℝ)..1, g (x.1,s*x.2)) =
    average 0 le_rfl (nemytskiiMap g (L x)) 1
  rw [average_apply]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le zero_le_one] at hs
  simp [hn,L,z,coe_clip hs,mul_comm]

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
lemma integralMean_mul (g : P × ℝ → ℝ) (x : P × ℝ) :
    x.2 * integralMean g x = ∫ s in (0:ℝ)..x.2, g (x.1,s) := by
  by_cases hx : x.2 = 0
  · simp [hx]
  rw [integralMean, intervalIntegral.integral_comp_mul_right (fun s => g (x.1,s)) hx,
    zero_mul,one_mul,smul_eq_mul,mul_inv_cancel_left₀ hx]

variable [FiniteDimensional ℝ P]

theorem smooth_primitive {g : P × ℝ → ℝ} (hg : ContDiffAt ℝ n g (p,0)) :
    ∃ H : P × ℝ → ℝ, ContDiffAt ℝ n H (p,0) ∧ (∀ r, H (r,0) = 0) ∧
      ∀ᶠ x in 𝓝 (p,(0:ℝ)), HasDerivAt (fun s => H (x.1,s)) (g x) x.2 := by
  obtain ⟨f,hf,_,he⟩ := compact_extension hg
  let H := fun x : P × ℝ => ∫ s in (0:ℝ)..x.2, f (x.1,s)
  have eq : H = fun x : P × ℝ => x.2 * integralMean f x :=
    funext fun x => (integralMean_mul f x).symm
  refine ⟨H,by rw [eq]; exact contDiffAt_snd.mul (integralMean_c hf),
    by intro r; simp [H],?_⟩
  filter_upwards [he] with x hx
  have hc : Continuous (fun s => f (x.1,s)) := hf.continuous.comp (continuous_const.prodMk continuous_id)
  rw [← hx]
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

theorem smooth_division {g : P × ℝ → ℝ} (hg : ContDiffAt ℝ (n+1:ℕ) g (p,0)) :
    ∃ A : P × ℝ → ℝ, ContDiffAt ℝ n A (p,0) ∧
      ∀ᶠ x in 𝓝 (p,(0:ℝ)), g x = g (x.1,0) + x.2 * A x := by
  obtain ⟨f,hf,_,he⟩ := compact_extension hg
  have hd : ContDiff ℝ n (lastD f) :=
    contDiff_iff_contDiffAt.mpr fun _ => lastD_smooth (n := n) hf.contDiffAt
  refine ⟨integralMean (lastD f),integralMean_c hd,?_⟩
  have ht : Tendsto (fun x : P × ℝ => (x.1,(0:ℝ))) (𝓝 (p,0)) (𝓝 (p,0)) := by
    exact continuousAt_fst.prodMk continuousAt_const
  filter_upwards [he,ht.eventually he] with x hx hz
  have hc : Continuous (fun s => lastD f (x.1,s)) :=
    hd.continuous.comp (continuous_const.prodMk continuous_id)
  have hi : (∫ s in (0:ℝ)..x.2, lastD f (x.1,s)) = f x - f (x.1,0) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => f (x.1,t)) (fun t _ =>
        lastD_eq (x := (x.1,t)) (n := n) hf.contDiffAt) (hc.intervalIntegrable _ _)
  rw [integralMean_mul,hi,← hx,← hz]
  ring

end CrossZero.Saddle
