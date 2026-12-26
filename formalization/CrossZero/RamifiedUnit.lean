module

public import CrossZero.RamifiedTrace

@[expose] public section

/-! The joint unit is strictly positive, including at zero incoming
distance. No lower bound on that distance is needed. -/
noncomputable section
open Set Filter Topology Real
open scoped ContDiff unitInterval
namespace CrossZero.Ramified.Transit
open Saddle
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {p : P}
    (c : Transit p) {U : ℝ} {z : State P}

def data (U : ℝ) (z : State P) : Input P :=
  (z.1,z.2.1,z.2.2*exp (c.H (z.1,z.2.1)),z.2.1/U)

def coeff (U : ℝ) (z : State P) :=
  exp (c.H (z.1,z.2.1)) * exp (c.S (c.data U z) 1) * (1/U)^(c.expo z.1) * exp (-c.H (z.1,U))

lemma coeff_pos (hu : 0 < U) (z : State P) :
    0 < c.coeff U z := by unfold coeff; positivity

lemma data0 (U : ℝ) : c.data U (origin p) = start p := by simp [data,origin,start]

lemma data_c (U : ℝ) : ContDiffAt ℝ 8 (c.data U) (origin p) := by
  have h : ContDiffAt ℝ 8 (fun z : State P => c.H (z.1,z.2.1)) (origin p) :=
    (c.Hc.of_le (by norm_num : (8:ℕ∞ω) ≤ 10)).comp _
      (f := fun z : State P => (z.1,z.2.1)) (by fun_prop)
  unfold data
  fun_prop

lemma coeff_c (hu : 0 < U) (hh : ContDiffAt ℝ 10 c.H (p,U)) :
    ContDiffAt ℝ 8 (c.coeff U) (origin p) := by
  have h₁ : ContDiffAt ℝ 8 (fun z : State P => c.H (z.1,z.2.1)) (origin p) :=
    (c.Hc.of_le (by norm_num : (8:ℕ∞ω) ≤ 10)).comp _
      (f := fun z : State P => (z.1,z.2.1)) (by fun_prop)
  have h₂ : ContDiffAt ℝ 8 (fun z : State P => c.S (c.data U z) 1) (origin p) := by
    have hs := c.Sc
    rw [← c.data0 U] at hs
    exact (evalCLM (1:I) (E := ℝ)).contDiff.contDiffAt.comp _ (hs.comp _ (f := c.data U) (c.data_c U))
  have h₃ : ContDiffAt ℝ 8 (fun z : State P => (1/U)^(c.expo z.1)) (origin p) :=
    contDiffAt_const.rpow (ContDiffAt.comp (g := c.expo) (f := @Prod.fst P (ℝ × ℝ))
      (origin p) (c.expoC.of_le (by norm_num)) contDiffAt_fst) (by positivity)
  have h₄ : ContDiffAt ℝ 8 (fun z : State P => c.H (z.1,U)) (origin p) :=
    (hh.of_le (by norm_num : (8:ℕ∞ω) ≤ 10)).comp _
      (f := fun z : State P => (z.1,U)) (by fun_prop)
  exact ((h₁.exp.mul h₂.exp).mul h₃).mul h₄.neg.exp

lemma endpoints (ht : 0 < z.2.1) (hu : 0 < U)
    {y : ℝ → ℝ} (h0 : y 0 = 0) (hy : ∀ s : I, y s = c.S (c.data U z) s) :
    (c.path (c.data U z) y 0).2 = z.2 ∧
    (c.path (c.data U z) y 1).2 = (U,z.2.2*z.2.1^(c.expo z.1)*c.coeff U z) := by
  have h1 : y 1 = c.S (c.data U z) 1 := hy 1
  have e : (c.data U z).u 1 = U := by
    rw [Input.u_one]
    change z.2.1 / (z.2.1/U) = U
    field_simp
  constructor
  · simp only [Form.path,Form.w,Form.amp,Input.u_zero,Input.r_zero,h0,Input.W,Input.t,data,
      exp_zero,mul_one,one_rpow,mul_assoc,← exp_add,add_neg_cancel,Prod.mk.eta]
  rw [Form.path,Form.w,Form.amp,e,Input.r_one,h1,coeff]
  refine Prod.ext rfl ?_
  change z.2.2*exp (c.H (z.1,z.2.1))*exp (c.S (c.data U z) 1) * (z.2.1/U)^(c.expo z.1) *
    exp (-c.H (z.1,U)) = _
  rw [show z.2.1 / U = z.2.1 * (1/U) by ring, Real.mul_rpow ht.le (by positivity)]
  ring

end CrossZero.Ramified.Transit
