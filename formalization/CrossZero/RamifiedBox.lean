module

public import CrossZero.RamifiedMotion

@[expose] public section

/-! Simultaneous control of all intermediate points, including near
the outgoing boundary where the rescaled denominator tends to zero. -/
noncomputable section
open Set Filter Topology Real Metric
open scoped ContDiff unitInterval
namespace CrossZero.Ramified.Transit
open Saddle
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {p : P}

variable (c : Transit p)

def test (x : Input P) (u : ℝ) (s : I) : State P :=
  (x.1,u,c.Z (x,s,c.S x s) * exp (-c.H (x.1,u)))

lemma test_tendsto (s : I) :
    Tendsto (fun z : (Input P × ℝ) × I => c.test z.1.1 z.1.2 z.2)
      (𝓝 ((start p,0),s)) (𝓝 (origin p)) := by
  let a := ((start p,(0:ℝ)),s)
  have hs : ContinuousAt (fun z : (Input P × ℝ) × I => c.S z.1.1 z.2) a := by
    have hS : ContinuousAt (fun z : (Input P × ℝ) × I => c.S z.1.1) a :=
      ContinuousAt.comp (g := c.S) (x := a) (f := fun z : (Input P × ℝ) × I => z.1.1)
        c.Sc.continuousAt (by fun_prop)
    exact continuous_eval.continuousAt.comp (x := a)
      (f := fun z => (c.S z.1.1,z.2)) (hS.prodMk continuousAt_snd)
  have hZ : ContinuousAt (fun z : (Input P × ℝ) × I => c.Z (z.1.1,z.2,c.S z.1.1 z.2)) a := by
    have hzt : ContinuousAt c.Z (start p,s,c.S (start p) s) := by
      rw [c.S0,ContinuousMap.zero_apply]
      exact (c.Z_smooth s).continuousAt
    exact hzt.comp (x := a) (f := fun z => (z.1.1,(z.2:ℝ),c.S z.1.1 z.2)) (by fun_prop)
  have hH : ContinuousAt (fun z : (Input P × ℝ) × I => c.H (z.1.1.1,z.1.2)) a :=
    ContinuousAt.comp (g := c.H) (x := a) (f := fun z : (Input P × ℝ) × I => (z.1.1.1,z.1.2))
      c.Hc.continuousAt (by fun_prop)
  have ht : ContinuousAt (fun z : (Input P × ℝ) × I => c.test z.1.1 z.1.2 z.2) a := by
    unfold test; fun_prop
  have he : c.test (start p) 0 s = origin p := by simp [test,Form.Z,Input.W,start,origin]
  rw [← he]
  exact ht

variable {O : State P → Prop}

lemma test_good (hO : ∀ᶠ z in 𝓝 (origin p), O z) : ∀ᶠ z in 𝓝 (start p,(0:ℝ)), ∀ s : I, O (c.test z.1 z.2 s) := by
  suffices ∀ᶠ z in 𝓝 (start p,(0:ℝ)), ∀ s : I, s ∈ univ → O (c.test z.1 z.2 s) by
    simpa using this
  apply isCompact_univ.eventually_forall_of_forall_eventually
  exact fun s _ => (c.test_tendsto s).eventually hO

lemma path_good (hO : ∀ᶠ z in 𝓝 (origin p), O z) : ∀ᶠ z in 𝓝 (start p,(0:ℝ)), z.1.j ∈ Ioo (0:ℝ) 1 →
    0 < z.1.t → z.1.t = z.1.j*z.2 → ∀ y : ℝ → ℝ, (∀ s : I, y s = c.S z.1 s) →
    ∀ s ∈ I, O (c.path z.1 y s) := by
  obtain ⟨ε,hε,h⟩ := Metric.eventually_nhds_iff.mp (c.test_good hO)
  filter_upwards [ball_mem_nhds (start p,(0:ℝ)) hε] with z hz hj ht he y hy s hs
  have hr := Input.r_mem hj.2.le hs
  have hp := hj.1.trans_le hr.1
  have hu : 0 < z.1.u s := div_pos ht hp
  have hU : 0 < z.2 := pos_of_mul_pos_right (he ▸ ht : 0 < z.1.j*z.2) hj.1.le
  have hlu : z.1.u s ≤ z.2 := by
    rw [Input.u, div_le_iff₀ hp,he,mul_comm]
    exact mul_le_mul_of_nonneg_left hr.1 hU.le
  have hn : dist (z.1,z.1.u s) (start p,(0:ℝ)) < ε := by
    rw [mem_ball,Prod.dist_eq,max_lt_iff,dist_zero_right,Real.norm_eq_abs,abs_of_pos hU] at hz
    rw [Prod.dist_eq,max_lt_iff,dist_zero_right,Real.norm_eq_abs,abs_of_pos hu]
    exact ⟨hz.1,hlu.trans_lt hz.2⟩
  have hx := h hn ⟨s,hs⟩
  have eg : c.path z.1 y s = c.test z.1 (z.1.u s) ⟨s,hs⟩ := by
    unfold Form.path Form.w Form.amp test
    rw [c.Z_eq (x := (z.1,s,c.S z.1 ⟨s,hs⟩)) hp,← hy ⟨s,hs⟩]
  exact eg.symm ▸ hx

end CrossZero.Ramified.Transit
