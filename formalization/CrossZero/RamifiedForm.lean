module

public import CrossZero.Hadamard
public import CrossZero.ProfileODE

@[expose] public section

/-! A logarithmic saddle equation with arbitrary finite-dimensional
parameters. First suppose the contracting exponent is large. We will
achieve this by taking a root of the expanding coordinate. -/
noncomputable section
open Set Filter Topology Real
open scoped ContDiff
namespace CrossZero.Ramified
open Saddle
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

abbrev State (P : Type) := P × ℝ × ℝ
def origin (p : P) : State P := (p,0,0)

structure Form (p : P) where
  rate : State P → ℝ
  rateC : ContDiffAt ℝ 11 rate (origin p)
  large : 30 < rate (origin p)
  H : P × ℝ → ℝ
  R : (P × ℝ) × ℝ → ℝ
  Hc : ContDiffAt ℝ 10 H (p,0)
  H0 : ∀ q, H (q,0) = 0
  Rc : ContDiff ℝ 8 R
  Rs : HasCompactSupport R
  factor : ∀ᶠ z in 𝓝 (origin p), rate z = rate (origin z.1) +
    z.2.1 * lastD H (z.1,z.2.1) + (z.2.2 * exp (H (z.1,z.2.1))) *
      R ((z.1,z.2.2 * exp (H (z.1,z.2.1))),z.2.1)

variable {p : P}

def Form.expo (c : Form p) (q : P) := c.rate (origin q)

lemma Form.expoC (c : Form p) : ContDiffAt ℝ 11 c.expo p :=
  c.rateC.comp p (f := origin) (by unfold origin; fun_prop)

theorem form [FiniteDimensional ℝ P] [CompleteSpace P] {r : State P → ℝ}
    (hr : ContDiffAt ℝ 11 r (origin p)) (hp : 30 < r (origin p)) :
    ∃ c : Form p, c.rate = r := by
  let F : P × ℝ → ℝ := fun x => r (x.1,x.2,0)
  have hf : ContDiffAt ℝ 11 F (p,0) :=
    ContDiffAt.comp (g := r) (f := fun x : P × ℝ => (x.1,x.2,(0:ℝ))) (p,0) hr (show ContDiffAt ℝ 11
      (fun x : P × ℝ => (x.1,x.2,(0:ℝ))) (p,0) by fun_prop)
  obtain ⟨A,ha,he⟩ := smooth_division (n := 10) hf
  obtain ⟨H,hH,h0,hv⟩ := smooth_primitive ha
  let G : (P × ℝ) × ℝ → ℝ := fun x => r (x.1.1,x.1.2,x.2)
  have hg : ContDiffAt ℝ 11 G ((p,0),0) :=
    ContDiffAt.comp (g := r) (f := fun x : (P × ℝ) × ℝ => (x.1.1,x.1.2,x.2)) ((p,0),0) hr (show ContDiffAt ℝ 11
      (fun x : (P × ℝ) × ℝ => (x.1.1,x.1.2,x.2)) ((p,0),0) by fun_prop)
  obtain ⟨B,hB,hG⟩ := smooth_division (n := 10) hg
  let u := fun x : (P × ℝ) × ℝ => (x.1.1,x.2)
  let w := fun x : (P × ℝ) × ℝ => x.1.2 * exp (-H (u x))
  let R := fun x => exp (-H (u x)) * B (u x,w x)
  have hw : ContDiffAt ℝ 8 H (p,0) := hH.of_le (by norm_num)
  have hE : ContDiffAt ℝ 8 (fun x => exp (-H (u x))) ((p,0),0) :=
    (hw.comp _ (f := u) (by unfold u; fun_prop)).neg.exp
  have hR : ContDiffAt ℝ 8 R ((p,0),0) := by
    have hB' : ContDiffAt ℝ 8 B (u ((p,0),0),w ((p,0),0)) := by
      simpa [u,w] using (hB.of_le (by norm_num : (8:ℕ∞ω) ≤ 10))
    exact hE.mul (hB'.comp _ (f := fun x => (u x,w x))
      ((show ContDiffAt ℝ 8 u ((p,0),0) by unfold u; fun_prop).prodMk
        ((contDiffAt_snd.comp _ contDiffAt_fst).mul hE)))
  obtain ⟨R',hc,hs,hg'⟩ := compact_extension (n := 8) hR
  refine ⟨⟨r,hr,hp,H,R',hH,h0,hc,hs,?_⟩,rfl⟩
  let a : State P → P × ℝ := fun z => (z.1,z.2.1)
  let b : State P → (P × ℝ) × ℝ := fun z => (a z,z.2.2)
  let r' : State P → (P × ℝ) × ℝ := fun z => ((z.1,z.2.2 * exp (H (a z))),z.2.1)
  have hat : Tendsto a (𝓝 (origin p)) (𝓝 (p,0)) :=
    (show ContinuousAt a (origin p) by unfold a; fun_prop)
  have hbt : Tendsto b (𝓝 (origin p)) (𝓝 ((p,0),0)) :=
    (show ContinuousAt b (origin p) by unfold b a; fun_prop)
  have hrt : Tendsto r' (𝓝 (origin p)) (𝓝 ((p,0),0)) := by
    have hca : ContinuousAt (fun z => H (a z)) (origin p) := hH.continuousAt.comp (f := a) hat
    have hrc : ContinuousAt r' (origin p) := by unfold r'; fun_prop
    simpa only [ContinuousAt,r',origin,zero_mul] using hrc
  filter_upwards [hat.eventually he,hat.eventually hv,hbt.eventually hG,hrt.eventually hg']
    with z h1 h2 h3 h4
  have hA : lastD H (z.1,z.2.1) = A (z.1,z.2.1) := h2.deriv
  change r z = r (z.1,z.2.1,0) + z.2.2 * B ((z.1,z.2.1),z.2.2) at h3
  change r (z.1,z.2.1,0) = r (origin z.1) + z.2.1 * A (z.1,z.2.1) at h1
  change R' ((z.1,z.2.2*exp (H (z.1,z.2.1))),z.2.1) = _ at h4
  rw [h3,h1,hA,h4]
  simp only [R,w,u,r',a, mul_assoc, ← Real.exp_add, add_neg_cancel, exp_zero, mul_one]
  rw [← mul_assoc (exp _), ← Real.exp_add, add_neg_cancel, exp_zero, one_mul]

end CrossZero.Ramified
