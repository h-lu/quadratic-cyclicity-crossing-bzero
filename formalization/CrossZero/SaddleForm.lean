module

public import CrossZero.SaddleRates
public import CrossZero.Hadamard
public import CrossZero.ProfileODE

@[expose] public section

/-! A primitive removes dependence on the expanding coordinate along
the weak axis. Only a factor divisible by the contracting variable remains. -/
noncomputable section
open Filter Set Topology Real
open scoped ContDiff
namespace CrossZero.Saddle

structure Form (d : ℝ) extends Chart d where
  H : Params × ℝ → ℝ
  R : (Params × ℝ) × ℝ → ℝ
  Hc : ContDiffAt ℝ 10 H (ref d,0)
  H0 : ∀ p, H (p,0) = 0
  Rc : ContDiff ℝ 4 R
  Rs : HasCompactSupport R
  factor : ∀ᶠ z in 𝓝 (origin d), toChart.rate z = toChart.expo z.1 +
    z.2.1 * lastD H (z.1,z.2.1) + (z.2.2 * exp (H (z.1,z.2.1))) *
      R ((z.1,z.2.2 * exp (H (z.1,z.2.1))),z.2.1)

variable {d : ℝ}

theorem form (c : Chart d) : Nonempty (Form d) := by
  let p := ref d
  let F : Params × ℝ → ℝ := fun x => c.rate (x.1,x.2,0)
  have hf : ContDiffAt ℝ 11 F (p,0) :=
    ContDiffAt.comp (g := c.rate) (f := fun x : Params × ℝ => (x.1,x.2,(0:ℝ))) (p,0) c.rateC (show ContDiffAt ℝ 11
      (fun x : Params × ℝ => (x.1,x.2,(0:ℝ))) (p,0) by fun_prop)
  obtain ⟨A,ha,he⟩ := smooth_division (n := 10) hf
  obtain ⟨H,hH,h0,hv⟩ := smooth_primitive ha
  let G : (Params × ℝ) × ℝ → ℝ := fun x => c.rate (x.1.1,x.1.2,x.2)
  have hg : ContDiffAt ℝ 11 G ((p,0),0) :=
    ContDiffAt.comp (g := c.rate) (f := fun x : (Params × ℝ) × ℝ => (x.1.1,x.1.2,x.2)) ((p,0),0) c.rateC (show ContDiffAt ℝ 11
      (fun x : (Params × ℝ) × ℝ => (x.1.1,x.1.2,x.2)) ((p,0),0) by fun_prop)
  obtain ⟨B,hB,hG⟩ := smooth_division (n := 10) hg
  let u := fun x : (Params × ℝ) × ℝ => (x.1.1,x.2)
  let w := fun x : (Params × ℝ) × ℝ => x.1.2 * exp (-H (u x))
  let R := fun x => exp (-H (u x)) * B (u x,w x)
  have hw : ContDiffAt ℝ 4 H (p,0) := hH.of_le (by norm_num)
  have hE : ContDiffAt ℝ 4 (fun x => exp (-H (u x))) ((p,0),0) :=
    (hw.comp _ (f := u) (by unfold u; fun_prop)).neg.exp
  have hR : ContDiffAt ℝ 4 R ((p,0),0) := by
    have hB' : ContDiffAt ℝ 4 B (u ((p,0),0),w ((p,0),0)) := by
      simpa [u,w] using (hB.of_le (by norm_num : (4:ℕ∞ω) ≤ 10))
    exact hE.mul (hB'.comp _ (f := fun x => (u x,w x))
      ((show ContDiffAt ℝ 4 u ((p,0),0) by unfold u; fun_prop).prodMk
        ((contDiffAt_snd.comp _ contDiffAt_fst).mul hE)))
  obtain ⟨R',hc,hs,hg'⟩ := compact_extension (n := 4) hR
  refine ⟨⟨c,H,R',hH,h0,hc,hs,?_⟩⟩
  let a : State → Params × ℝ := fun z => (z.1,z.2.1)
  let b : State → (Params × ℝ) × ℝ := fun z => (a z,z.2.2)
  let r : State → (Params × ℝ) × ℝ := fun z => ((z.1,z.2.2 * exp (H (a z))),z.2.1)
  have hat : Tendsto a (𝓝 (origin d)) (𝓝 (p,0)) :=
    (show ContinuousAt a (origin d) by unfold a; fun_prop)
  have hbt : Tendsto b (𝓝 (origin d)) (𝓝 ((p,0),0)) :=
    (show ContinuousAt b (origin d) by unfold b a; fun_prop)
  have hrt : Tendsto r (𝓝 (origin d)) (𝓝 ((p,0),0)) := by
    have hca : ContinuousAt (fun z => H (a z)) (origin d) := hH.continuousAt.comp (f := a) hat
    have hrc : ContinuousAt r (origin d) := by unfold r; fun_prop
    simpa only [ContinuousAt,r,origin,zero_mul,p] using hrc
  filter_upwards [hat.eventually he,hat.eventually hv,hbt.eventually hG,hrt.eventually hg']
    with z h1 h2 h3 h4
  have hA : lastD H (z.1,z.2.1) = A (z.1,z.2.1) := h2.deriv
  change c.rate z = c.rate (z.1,z.2.1,0) + z.2.2 * B ((z.1,z.2.1),z.2.2) at h3
  change c.rate (z.1,z.2.1,0) = c.expo z.1 + z.2.1 * A (z.1,z.2.1) at h1
  change R' ((z.1,z.2.2*exp (H (z.1,z.2.1))),z.2.1) = _ at h4
  rw [h3,h1,hA,h4]
  simp only [R,w,u,r,a, mul_assoc, ← Real.exp_add, add_neg_cancel, exp_zero, mul_one]
  rw [← mul_assoc (exp _), ← Real.exp_add, add_neg_cancel, exp_zero, one_mul]

end CrossZero.Saddle
