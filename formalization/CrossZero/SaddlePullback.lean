module

public import CrossZero.DulacProfile
public import CrossZero.Reclock

@[expose] public section

/-! Transfer normalized equations to the original field using the local inverse. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Saddle.Chart

variable {d : ℝ} (c : Chart d)

def back (z : State) : Plane := (c.xx z,c.vv z-1)
def slow (z : State) := c.L (c.unrect z)

lemma slowC : ContDiffAt ℝ 11 c.slow (origin d) := by
  have h := c.Lc
  rw [← c.unrect_origin] at h
  exact h.comp _ (f := c.unrect) (c.unrectC.of_le (by norm_num))

lemma slow0 : c.slow (origin d) = d*Power.Negative.rad d :=
  (congrArg c.L c.unrect_origin).trans c.L0

lemma backC : ContDiffAt ℝ 12 c.back (origin d) := c.xxc.prodMk (c.vvc.sub contDiffAt_const)

lemma back0 : c.back (origin d) = (-Power.Negative.rad d,-1) := by
  simp [back,c.xx0,c.vv0]

lemma xneg : ∀ᶠ z in 𝓝 (origin d), (c.back z).1 < 0 := by
  exact c.xxc.continuousAt.eventually
    (gt_mem_nhds (show c.xx (origin d) < 0 by
      rw [c.xx0]; exact neg_neg_of_pos (Power.Negative.rad_pos c.small_d)))

lemma linear_solve {a b x y X Y k : ℝ}
    (h : 0 < 1-a*b)
    (h1 : x-a*y = k*(X-a*Y)) (h2 : y-b*x = k*(Y-b*X)) :
    x = k*X ∧ y = k*Y := by
  constructor
  · apply mul_left_cancel₀ h.ne'
    linear_combination h1 + a*h2
  · apply mul_left_cancel₀ h.ne'
    linear_combination h2 + b*h1

def Pull (z : State) := ∀ (u w : ℝ → ℝ) (s k : ℝ), z = (z.1,u s,w s) →
  HasDerivAt u (k*z.2.1) s → HasDerivAt w (-k*c.rate z*z.2.2) s →
    HasDerivAt (fun t => c.back (z.1,u t,w t))
      ((k/c.slow z) • z.1.field.eval (c.back z)) s

set_option maxHeartbeats 700000 in
lemma pullback : ∀ᶠ z in 𝓝 (origin d), c.Pull z := by
  have hft : Tendsto (fun z : State => (z.1,c.vv z)) (𝓝 (origin d)) (𝓝 (ref d,0)) := by
    rw [← c.vv0]; exact continuousAt_fst.prodMk c.vvc.continuousAt
  have hgt : Tendsto (fun z : State => (z.1,c.xx z)) (𝓝 (origin d))
      (𝓝 (ref d,-Power.Negative.rad d)) := by
    rw [← c.xx0]; exact continuousAt_fst.prodMk c.xxc.continuousAt
  filter_upwards [c.xxc.eventually (by norm_num),c.vvc.eventually (by norm_num),
    hft.eventually (c.fc.eventually (by norm_num)), hgt.eventually (c.gc.eventually (by norm_num)),
    c.unrectT.eventually c.velocities, c.unrectT.eventually c.rates,
    eventually_eventually_nhds.mpr c.right] with z hxx hvv hf hg he hr hi
  intro u w s k hz hu hw
  let Z := fun t => (z.1,u t,w t)
  have hZ : Z s = z := hz.symm
  have hzd : DifferentiableAt ℝ Z s :=
    differentiableAt_const _ |>.prodMk (hu.differentiableAt.prodMk hw.differentiableAt)
  let x := c.xx ∘ Z
  let v := c.vv ∘ Z
  have hx : HasDerivAt x (deriv x s) s := by
    rw [← hZ] at hxx
    exact ((hxx.differentiableAt (by norm_num)).comp _ hzd).hasDerivAt
  have hv : HasDerivAt v (deriv v s) s := by
    rw [← hZ] at hvv
    exact ((hvv.differentiableAt (by norm_num)).comp _ hzd).hasDerivAt
  have ex : x s = c.xx z := congrArg c.xx hZ
  have ev : v s = c.vv z := congrArg c.vv hZ
  have ht : Tendsto Z (𝓝 s) (𝓝 z) := by rw [← hZ]; exact hzd.continuousAt
  have h1 : (x - fun t => c.f (z.1,v t)) =ᶠ[𝓝 s] u :=
    (ht.eventually hi).mono fun t he' => congrArg (fun a : State => a.2.1) he'
  have h2 : (v - fun t => c.g (z.1,x t)) =ᶠ[𝓝 s] w :=
    (ht.eventually hi).mono fun t he' => congrArg (fun a : State => a.2.2) he'
  let a := lastD c.f (z.1,c.vv z)
  let b := lastD c.g (z.1,c.xx z)
  have hd1 : HasDerivAt (fun t => c.f (z.1,t)) a (v s) := by
    rw [ev]; exact partial_last (n := 12) (by decide) hf
  have hd2 : HasDerivAt (fun t => c.g (z.1,t)) b (x s) := by
    rw [ex]; exact partial_last (n := 12) (by decide) hg
  have hu' : deriv x s - a * deriv v s = k*z.2.1 :=
    (hx.sub (hd1.comp s hv)).unique (hu.congr_of_eventuallyEq h1)
  have hw' : deriv v s - b * deriv x s = -k*c.rate z*z.2.2 :=
    (hv.sub (hd2.comp s hx)).unique (hw.congr_of_eventuallyEq h2)
  have eu : c.U (c.unrect z) = z.2.1 := congrArg (fun r : State => r.2.1) hi.self_of_nhds
  have ew : c.W (c.unrect z) = z.2.2 := congrArg (fun r : State => r.2.2) hi.self_of_nhds
  have hp := hr.1.ne'
  have hs : deriv x s = (k/c.slow z)*X z.1 (c.xx z) (c.vv z) ∧
      deriv v s = (k/c.slow z)*Y z.1 (c.xx z) (c.vv z) := by
    apply linear_solve (a := a) (b := b) hr.2.2
    · rw [hu', show X z.1 (c.xx z) (c.vv z) - a*Y z.1 (c.xx z) (c.vv z) = _
        from he.1,eu,slow]
      field_simp
    · rw [hw',show Y z.1 (c.xx z) (c.vv z) - b*X z.1 (c.xx z) (c.vv z) = _
        from he.2,ew,rate,slow]
      ring
  apply (hx.prodMk (hv.sub_const 1)).congr_deriv
  rw [hs.1,hs.2,back,field]
  rfl

end CrossZero.Saddle.Chart
