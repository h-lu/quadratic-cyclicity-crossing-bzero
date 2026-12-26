module

public import CrossZero.RamifiedProfile

@[expose] public section

/-! Recover both components of the orbit from the regular equation. -/
noncomputable section
open Set Filter Topology Real
open scoped ContDiff unitInterval
namespace CrossZero.Ramified
open Saddle
variable {P : Type}

namespace Input
def u (x : Input P) (s : ℝ) := x.t / x.r s
def K (x : Input P) (s : ℝ) := (1-x.j) / x.r s

lemma u_der {x : Input P} {s : ℝ} (h : 0 < x.r s) : HasDerivAt x.u (x.K s*x.u s) s := by
  apply ((hasDerivAt_const s x.t).div (x.r_der s) h.ne').congr_deriv
  unfold K u
  ring

lemma u_zero (x : Input P) : x.u 0 = x.t := by simp [u,r_zero]
lemma u_one (x : Input P) : x.u 1 = x.t / x.j := by simp [u,r_one]

end Input

variable [NormedAddCommGroup P] [NormedSpace ℝ P] {p : P}
namespace Form
variable (c : Form p)

def amp (x : Input P) (y : ℝ → ℝ) (s : ℝ) :=
  x.W * exp (y s) * (x.r s)^(c.expo x.1)

def w (x : Input P) (y : ℝ → ℝ) (s : ℝ) :=
  c.amp x y s * exp (-c.H (x.1,x.u s))

def path (x : Input P) (y : ℝ → ℝ) (s : ℝ) : State P :=
  (x.1,x.u s,c.w x y s)

lemma w_amp (x : Input P) (y : ℝ → ℝ) (s : ℝ) :
    c.w x y s * exp (c.H (x.1,x.u s)) = c.amp x y s := by
  rw [w,mul_assoc,← exp_add,neg_add_cancel,exp_zero,mul_one]

lemma amp_der {x : Input P} {s : ℝ} {y : ℝ → ℝ} {v : ℝ}
    (h : 0 < x.r s) (hy : HasDerivAt y v s) :
    HasDerivAt (c.amp x y) (c.amp x y s * (v - x.K s*c.expo x.1)) s := by
  have hd := (x.r_der s).rpow_const (p := c.expo x.1) (Or.inl h.ne')
  apply ((hy.exp.const_mul x.W).mul hd).congr_deriv
  rw [Real.rpow_sub_one h.ne',amp,Input.K]
  ring

def Factored (z : State P) : Prop := c.rate z = c.expo z.1 +
    z.2.1 * lastD c.H (z.1,z.2.1) + (z.2.2 * exp (c.H (z.1,z.2.1))) *
      c.R ((z.1,z.2.2 * exp (c.H (z.1,z.2.1))),z.2.1)

lemma w_der {x : Input P} {s : ℝ} {y : ℝ → ℝ}
    (h : 0 < x.r s) (hy : HasDerivAt y (c.rhs (x,s,y s)) s)
    (hc : ContDiffAt ℝ 10 c.H (x.1,x.u s)) (hf : c.Factored (c.path x y s)) :
    HasDerivAt (c.w x y) (-x.K s*c.rate (c.path x y s)*c.w x y s) s := by
  have he : c.rhs (x,s,y s) = -x.K s * c.amp x y s *
      c.R ((x.1,c.amp x y s), x.u s) := by
    rw [c.rhs_eq (x := (x,s,y s)) h,c.Z_eq (x := (x,s,y s)) h,Input.K,
      ← neg_div,neg_sub]
    rfl
  rw [he] at hy
  have hH : HasDerivAt (fun r => c.H (x.1,r)) (lastD c.H (x.1,x.u s)) (x.u s) :=
    partial_last (n := 10) (by decide) hc
  have hw := (c.amp_der h hy).mul ((hH.comp s (Input.u_der h)).neg.exp)
  apply hw.congr_deriv
  have hq : c.rate (c.path x y s) = c.expo x.1 + x.u s * lastD c.H (x.1,x.u s) +
      c.amp x y s * c.R ((x.1,c.amp x y s),x.u s) := by
    simpa only [Factored,path,c.w_amp] using hf
  rw [hq,w]
  ring!

def Good (z : State P) : Prop :=
  c.Factored z ∧ ContDiffAt ℝ 10 c.H (z.1,z.2.1)

lemma good : ∀ᶠ z in 𝓝 (origin p), c.Good z := by
  have hh : Tendsto (fun z : State P => (z.1,z.2.1)) (𝓝 (origin p)) (𝓝 (p,0)) :=
    (show ContinuousAt (fun z : State P => (z.1,z.2.1)) (origin p) by fun_prop)
  exact c.factor.and (hh.eventually (c.Hc.eventually (by norm_num)))

end Form
end CrossZero.Ramified
