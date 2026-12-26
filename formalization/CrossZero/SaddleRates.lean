module

public import CrossZero.SaddleChart

@[expose] public section

/-! Exact divisibility of both components after straightening, and the saddle ratio. -/
noncomputable section
open Filter Set Topology
open scoped ContDiff
namespace CrossZero.Saddle
open Power.Negative

variable {d : ℝ}

namespace Curves
variable (c : Curves d)

def L (z : State) := z.1.b + z.1.α*z.2.2 +
    z.1.B*(z.2.1+c.f (z.1,z.2.2)) - lastD c.f (z.1,z.2.2)*z.2.2
def M (z : State) := -z.2.1 + lastD c.g (z.1,z.2.1) *
    (-1-z.1.k*(z.2.2+c.g (z.1,z.2.1))+z.1.α*z.2.1)

lemma velocities : ∀ᶠ z in 𝓝 (source d),
    X z.1 z.2.1 z.2.2 - lastD c.f (z.1,z.2.2)*Y z.1 z.2.1 z.2.2 = c.L z*c.U z ∧
    Y z.1 z.2.1 z.2.2 - lastD c.g (z.1,z.2.1)*X z.1 z.2.1 z.2.2 = -c.M z*c.W z := by
  have hf : Tendsto (fun z : State => (z.1,z.2.2)) (𝓝 (source d)) (𝓝 (ref d,0)) :=
    (show ContinuousAt (fun z : State => (z.1,z.2.2)) (source d) by fun_prop)
  have hg : Tendsto (fun z : State => (z.1,z.2.1)) (𝓝 (source d)) (𝓝 (ref d,-rad d)) :=
    (show ContinuousAt (fun z : State => (z.1,z.2.1)) (source d) by fun_prop)
  filter_upwards [hf.eventually c.stable,hg.eventually c.unstable] with z h1 h2
  unfold X Y L U M W
  unfold X Y at h1 h2
  constructor
  · linear_combination -h1
  · linear_combination -h2

lemma L0 : c.L (source d) = d*rad d := by
  simp only [source,L,c.f0]
  change 0 + 0*0+(-d/2)*(-rad d + -rad d) - _*0 = _
  ring

lemma M0 : c.M (source d) = rad d := by simp [source,M,c.gd]

lemma smooth_f : ContDiffAt ℝ 11 (fun z : State => lastD c.f (z.1,z.2.2)) (source d) :=
  (lastD_smooth (n := 11) (g := c.f) c.fc).comp (source d) (f := fun z : State => (z.1,z.2.2)) (by fun_prop)

lemma smooth_g : ContDiffAt ℝ 11 (fun z : State => lastD c.g (z.1,z.2.1)) (source d) :=
  (lastD_smooth (n := 11) (g := c.g) c.gc).comp (source d) (f := fun z : State => (z.1,z.2.1)) (by fun_prop)

lemma Lc : ContDiffAt ℝ 11 c.L (source d) := by
  have h := c.smooth_f
  have hf : ContDiffAt ℝ 11 (fun z : State => c.f (z.1,z.2.2)) (source d) :=
    (c.fc.of_le (by norm_num : (11:ℕ∞ω) ≤ 12)).comp _
      (f := fun z : State => (z.1,z.2.2)) (by fun_prop)
  unfold L Params.b Params.α Params.B
  fun_prop

lemma Mc : ContDiffAt ℝ 11 c.M (source d) := by
  have h := c.smooth_g
  have hg : ContDiffAt ℝ 11 (fun z : State => c.g (z.1,z.2.1)) (source d) :=
    (c.gc.of_le (by norm_num : (11:ℕ∞ω) ≤ 12)).comp _
      (f := fun z : State => (z.1,z.2.1)) (by fun_prop)
  unfold M Params.k Params.α
  fun_prop

lemma rates : ∀ᶠ z in 𝓝 (source d), 0 < c.L z ∧ 0 < c.M z ∧
    0 < 1 - lastD c.f (z.1,z.2.2)*lastD c.g (z.1,z.2.1) := by
  have h := c.small_d
  have hp := h.1
  have hr := rad_pos h
  have hj := (show ContinuousAt (fun _ => (1:ℝ)) (source d) from continuousAt_const).sub
    (c.smooth_f.continuousAt.mul c.smooth_g.continuousAt)
  exact (c.Lc.continuousAt.eventually (lt_mem_nhds (by rw [c.L0]; positivity))).and
    ((c.Mc.continuousAt.eventually (lt_mem_nhds (by rw [c.M0]; positivity))).and
      (hj.eventually (lt_mem_nhds (by simp [source,c.gd]))))

lemma g_flat : ∀ᶠ z in 𝓝 (ref d,-rad d), z.1.δ = 0 → lastD c.g z = 0 := by
  filter_upwards [eventually_eventually_nhds.mpr c.exact_line] with z hz hδ
  have ht : ContinuousAt (fun t => (z.1,t)) z.2 := by fun_prop
  have he : (fun t => c.g (z.1,t)) =ᶠ[𝓝 z.2] (fun _ => 0) :=
    (ht.eventually hz).mono fun _ h => h hδ
  exact ((hasDerivAt_const _ (0:ℝ)).congr_of_eventuallyEq he).deriv

end Curves

namespace Chart
variable (c : Chart d)

def rate (z : State) := c.M (c.unrect z) / c.L (c.unrect z)
def expo (p : Params) := c.rate (p,0,0)

lemma rate0 : c.rate (origin d) = d⁻¹ := by
  rw [rate,c.unrect_origin,c.M0,c.L0]
  have := rad_pos c.small_d
  have := c.small_d.1
  field_simp

lemma rateC : ContDiffAt ℝ 11 c.rate (origin d) := by
  have h := c.Mc.div c.Lc c.rates.self_of_nhds.1.ne'
  rw [← c.unrect_origin] at h
  exact h.comp _ (c.unrectC.of_le (by norm_num))

lemma expoC : ContDiffAt ℝ 11 c.expo (ref d) :=
  c.rateC.comp _ (f := fun p : Params => (p,0,0)) (by fun_prop)

lemma expo0 : c.expo (ref d) = d⁻¹ := c.rate0

lemma expo_large : 32 ≤ c.expo (ref d) := by
  rw [c.expo0, le_inv_comm₀ (by norm_num) c.small_d.1]
  simpa only [one_div] using c.small_d.2

lemma origin_eq : ∀ᶠ p in 𝓝 (ref d), c.unrect (p,0,0) = (p,c.x p,c.v p) := by
  have ht : Tendsto (fun p => (p,c.x p,c.v p)) (𝓝 (ref d)) (𝓝 (source d)) := by
    have h : ContinuousAt (fun p => (p,c.x p,c.v p)) (ref d) :=
      continuousAt_id.prodMk (c.xc.continuousAt.prodMk c.vc.continuousAt)
    simpa only [ContinuousAt,source,c.x0,c.v0] using h
  filter_upwards [ht.eventually c.left] with p hp
  have he : c.rect (p,c.x p,c.v p) = (p,0,0) := by
    simp [Curves.rect, Curves.U, Curves.W, c.fe, c.ge]
  rw [← he]
  exact Prod.ext rfl (Prod.ext hp.1 hp.2)

lemma expo_on_line : ∀ᶠ p in 𝓝 (ref d), p.δ = 0 →
    c.expo p = -c.x p / (p.b+2*p.B*c.x p) := by
  have ht : Tendsto (fun p => (p,c.x p)) (𝓝 (ref d)) (𝓝 (ref d,-rad d)) := by
    rw [← c.x0]; exact continuousAt_id.prodMk c.xc.continuousAt
  filter_upwards [c.origin_eq, ht.eventually c.g_flat, c.v_zero] with p hp hg hv hδ
  rw [expo,rate,hp,Curves.M,Curves.L]
  rw [c.fe]
  simp only [hg hδ,hv hδ,mul_zero,add_zero,zero_mul,sub_zero]
  ring

end Chart
end CrossZero.Saddle
