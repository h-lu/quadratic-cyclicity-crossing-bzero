module

public import CrossZero.BottomFlight

@[expose] public section

/-! Drift dependence of the outgoing separatrix, including the endpoint
limit at the moving equilibrium. -/
noncomputable section
open Filter Set Topology Real
open scoped ContDiff
namespace CrossZero.Saddle
open Power.Negative

def drift (d v : ℝ) : Params := (-d/2,0,0,0,v)
@[simp] lemma drift_zero (d : ℝ) : drift d 0 = ref d := rfl
@[simp] lemma drift_delta (d v : ℝ) : (drift d v).δ = v := rfl
@[fun_prop] lemma drift_smooth {n : ℕ∞ω} (d : ℝ) : ContDiff ℝ n (drift d) := by
  unfold drift; fun_prop

def deltaD (B : Params → ℝ) (d : ℝ) := deriv (fun v => B (drift d v)) 0

variable {d U : ℝ}

namespace Chart
variable (c : Chart d)

def height (z : ℝ × ℝ) := c.vv (drift d z.2,z.1,0)

lemma heightC : ContDiffAt ℝ 2 c.height (0,0) := by
  exact ContDiffAt.comp (g := c.vv)
    (f := fun z : ℝ × ℝ => (drift d z.2,z.1,(0:ℝ))) (0,0)
    (c.vvc.of_le (by norm_num : (2:ℕ∞ω) ≤ 12)) (by fun_prop)

lemma drift_slope : 0 < lastD c.height (0,0) := by
  have ht : ContinuousAt (drift d) 0 := (drift_smooth (n := 1) d).continuous.continuousAt
  have he : (fun v => c.x (drift d v) * c.height (0,v)) =ᶠ[𝓝 (0:ℝ)] fun v => -v := by
    filter_upwards [ht.eventually c.origin_eq,ht.eventually c.zero] with v hv hz
    have hh : c.height (0,v) = c.v (drift d v) := congrArg (fun z : State => z.2.2) hv
    rw [hh]
    exact eq_neg_of_add_eq_zero_left hz.2
  have hx : DifferentiableAt ℝ (fun v => c.x (drift d v)) 0 :=
    (c.xc.differentiableAt (by simp)).comp 0 (f := drift d)
      ((drift_smooth (n := 1) d).differentiable one_ne_zero _)
  have hv : HasDerivAt (fun v => c.height (0,v)) (lastD c.height (0,0)) 0 :=
    partial_last (n := 2) (by decide) c.heightC
  have hd := (hx.hasDerivAt.mul hv).unique (((hasDerivAt_id' (0:ℝ)).neg).congr_of_eventuallyEq he)
  have hh : c.height (0,0) = 0 := c.vv0
  rw [hh,drift_zero,c.x0,mul_zero,zero_add] at hd
  by_contra! h
  have := mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (rad_pos c.small_d).le) h
  linarith

def mark (U : ℝ) (z : Params × ℝ) : Mark :=
  ((z.1,c.xx (z.1,U,z.2)),c.vv (z.1,U,z.2))

lemma mark_ini (U : ℝ) (z : Params × ℝ) :
    ini (c.mark U z) = (z.1.field,c.back (z.1,U,z.2)) := rfl

end Chart

structure Exit (c : Form d) (U : ℝ) where
  pos : 0 < U
  upper : U-rad d ∈ Ioo (-rad d) 0
  base : c.mark U (ref d,0) = ((ref d,U-rad d),0)
  speed : 0 < lastD c.height (U,0)
  smooth : ContDiffAt ℝ 10 (c.mark U) (ref d,0)
  exact_q : ∀ᶠ z in 𝓝 (ref d,(0:ℝ)), z.1.δ = 0 → (c.mark U z).2 = z.2

theorem exit_sections (c : Form d) : ∀ᶠ U in 𝓝[>] (0:ℝ), Nonempty (Exit c U) := by
  have ht : Tendsto (fun v => (ref d,v,(0:ℝ))) (𝓝[>] (0:ℝ)) (𝓝 (origin d)) :=
    tendsto_const_nhds.prodMk_nhds ((show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds)
  have hu : Tendsto (fun v => (v,(0:ℝ))) (𝓝[>] (0:ℝ)) (𝓝 (0,0)) :=
    (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds
  have hr := rad_pos c.small_d
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds,
    ht.eventually (c.unrectC.eventually (by norm_num)),
    ht.eventually (eventually_eventually_nhds.mpr c.on_line),
    hu.eventually ((lastD_smooth (n := 1) c.heightC).continuousAt.eventually
      (lt_mem_nhds c.drift_slope))] with U hp hU hc he hd
  have hU' : 0 < U := hp
  have heq := he.self_of_nhds (show (ref d).δ = 0 from rfl)
  have hv : c.vv (ref d,U,0) = 0 := by
    have h := congrArg Prod.snd heq
    exact sub_left_inj.mp h
  have hx : c.xx (ref d,U,0) = U-rad d := by
    have h := congrArg Prod.fst heq
    change c.xx (ref d,U,0) = U + c.f (ref d,0) at h
    rw [h,c.f0,sub_eq_add_neg]
  let g := fun z : Params × ℝ => (z.1,U,z.2)
  have hg : ContDiffAt ℝ 10 g (ref d,0) := by unfold g; fun_prop
  have hh : ContDiffAt ℝ 10 (fun z => c.unrect (g z)) (ref d,0) :=
    ContDiffAt.comp (g := c.unrect) (f := g) (ref d,0)
      (hc.of_le (by norm_num : (10:ℕ∞ω) ≤ 12)) hg
  refine ⟨⟨hU',⟨by linarith,by linarith⟩,by simp [Chart.mark,hx,hv],hd,
    (hh.fst.prodMk hh.snd.fst).prodMk hh.snd.snd,?_⟩⟩
  filter_upwards [hg.continuousAt.eventually he] with z hz ha
  exact sub_left_inj.mp (congrArg Prod.snd (hz ha))

end CrossZero.Saddle
