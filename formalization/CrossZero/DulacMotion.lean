module

public import CrossZero.SaddlePullback

@[expose] public section

/-! Recover both components of the orbit from the regular equation. -/
noncomputable section
open Set Filter Topology Real
open scoped ContDiff unitInterval
namespace CrossZero.Saddle

namespace Input
def u (x : Input) (s : ℝ) := x.t / x.r s
def K (x : Input) (s : ℝ) := (1-x.j) / x.r s

lemma u_der {x : Input} {s : ℝ} (h : 0 < x.r s) : HasDerivAt x.u (x.K s*x.u s) s := by
  apply ((hasDerivAt_const s x.t).div (x.r_der s) h.ne').congr_deriv
  unfold K u
  ring

lemma u_zero (x : Input) : x.u 0 = x.t := by simp [u,r_zero]
lemma u_one (x : Input) : x.u 1 = x.t / x.j := by simp [u,r_one]

end Input

namespace Form
variable {d : ℝ} (c : Form d)

def amp (x : Input) (y : ℝ → ℝ) (s : ℝ) :=
  x.W * exp (y s) * (x.r s)^(c.expo x.1)

def w (x : Input) (y : ℝ → ℝ) (s : ℝ) :=
  c.amp x y s * exp (-c.H (x.1,x.u s))

def path (x : Input) (y : ℝ → ℝ) (s : ℝ) : State :=
  (x.1,x.u s,c.w x y s)

lemma w_amp (x : Input) (y : ℝ → ℝ) (s : ℝ) :
    c.w x y s * exp (c.H (x.1,x.u s)) = c.amp x y s := by
  rw [w,mul_assoc,← exp_add,neg_add_cancel,exp_zero,mul_one]

lemma amp_der {x : Input} {s : ℝ} {y : ℝ → ℝ} {v : ℝ}
    (h : 0 < x.r s) (hy : HasDerivAt y v s) :
    HasDerivAt (c.amp x y) (c.amp x y s * (v - x.K s*c.expo x.1)) s := by
  have hd := (x.r_der s).rpow_const (p := c.expo x.1) (Or.inl h.ne')
  apply ((hy.exp.const_mul x.W).mul hd).congr_deriv
  rw [Real.rpow_sub_one h.ne',amp,Input.K]
  ring

def Factored (z : State) : Prop := c.rate z = c.expo z.1 +
    z.2.1 * lastD c.H (z.1,z.2.1) + (z.2.2 * exp (c.H (z.1,z.2.1))) *
      c.R ((z.1,z.2.2 * exp (c.H (z.1,z.2.1))),z.2.1)

lemma w_der {x : Input} {s : ℝ} {y : ℝ → ℝ}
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

def Good (z : State) : Prop := c.Factored z ∧ ContDiffAt ℝ 10 c.H (z.1,z.2.1) ∧
  c.Pull z ∧ (c.back z).1 < 0 ∧ 0 < c.slow z ∧ ContinuousAt c.slow z

lemma good : ∀ᶠ z in 𝓝 (origin d), c.Good z := by
  have hh : Tendsto (fun z : State => (z.1,z.2.1)) (𝓝 (origin d)) (𝓝 (ref d,0)) :=
    (show ContinuousAt (fun z : State => (z.1,z.2.1)) (origin d) by fun_prop)
  have hp : 0 < c.slow (origin d) := by
    rw [c.slow0]; exact mul_pos c.small_d.1 (Power.Negative.rad_pos c.small_d)
  exact c.factor.and ((hh.eventually (c.Hc.eventually (by norm_num))).and
    (c.pullback.and (c.xneg.and ((c.slowC.continuousAt.eventually (lt_mem_nhds hp)).and
      ((c.slowC.eventually (by norm_num)).mono fun _ h => h.continuousAt)))))

lemma path_segment {x : Input} {y : ℝ → ℝ} (hj : x.j ∈ Ioo (0:ℝ) 1)
    (hy : ∀ s ∈ I, HasDerivAt y (c.rhs (x,s,y s)) s)
    (he : ∀ s ∈ I, c.Good (c.path x y s)) :
    ∃ T > 0, ∃ γ, Segment x.1.field γ T ∧ γ 0 = c.back (c.path x y 0) ∧
      γ T = c.back (c.path x y 1) ∧ ∀ s ∈ Icc 0 T, (γ s).1 < 0 := by
  let a := fun s => x.K s / c.slow (c.path x y s)
  have hr (s) (hs : s ∈ I) := hj.1.trans_le (Input.r_mem hj.2.le hs).1
  have ha (s) (hs : s ∈ I) : 0 < a s :=
    div_pos (div_pos (sub_pos.mpr hj.2) (hr s hs)) (he s hs).2.2.2.2.1
  have hw (s) (hs : s ∈ I) :=
    c.w_der (hr s hs) (hy s hs) (he s hs).2.1 (he s hs).1
  have hc : ContinuousOn a I := by
    intro s hs
    have hk : ContinuousAt x.K s :=
      continuousAt_const.div (x.r_der _).continuousAt (hr s hs).ne'
    have ht : ContinuousAt (c.path x y) s := continuousAt_const.prodMk
      ((Input.u_der (hr s hs)).continuousAt.prodMk (hw s hs).continuousAt)
    exact (hk.div ((he s hs).2.2.2.2.2.comp ht) (he s hs).2.2.2.2.1.ne').continuousWithinAt
  have hd (s) (hs : s ∈ I) :
      HasDerivAt (fun t => c.back (c.path x y t))
        (a s • x.1.field.eval (c.back (c.path x y s))) s :=
    (he s hs).2.2.1 _ _ s (x.K s) rfl (Input.u_der (hr s hs)) (hw s hs)
  obtain ⟨T,hT,γ,hγ,h₀,h₁,h⟩ := reclock (X := x.1.field) ha hc hd
  refine ⟨T,hT,γ,hγ,h₀,h₁,?_⟩
  intro t ht
  obtain ⟨s,hs,rfl'⟩ := h t ht
  rw [rfl']
  exact (he s hs).2.2.2.1

end Form
end CrossZero.Saddle
