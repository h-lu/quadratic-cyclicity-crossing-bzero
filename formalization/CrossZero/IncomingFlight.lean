module

public import CrossZero.TopEnergy

@[expose] public section

/-! The upper turning height on a section of the incoming regular
flight, including the two independent nonzero first derivatives. -/
noncomputable section
open Filter Set Topology Real
open scoped ContDiff
namespace CrossZero.Saddle
open Power.Negative

variable {d W : ℝ}

lemma height_decreases {Q g : ℝ → ℝ} {a : ℝ} (h : Power.Negative.small d)
    (h0 : Q 0 = top d) (hd : HasDerivAt Q a 0) (hg : ContinuousAt g 0) (hn : g 0 < 0)
    (he : ∀ᶠ t in 𝓝[>] (0:ℝ), Q t^d * (Q t - top d) ≤ t * g t) : a < 0 := by
  have hq : 0 < Q 0 := by rw [h0]; linarith [top_large h]
  have hs : Tendsto (fun t => t⁻¹ * (Q t - top d)) (𝓝[>] (0:ℝ)) (𝓝 a) := by
    simpa only [zero_add,smul_eq_mul,h0] using hd.tendsto_slope_zero_right
  have hp := (Real.continuous_rpow_const h.1.le).continuousAt.comp hd.continuousAt
  have he' : (Q 0)^d*a ≤ g 0 := by
    apply le_of_tendsto_of_tendsto (hp.continuousWithinAt.tendsto.mul hs)
      hg.continuousWithinAt.tendsto
    filter_upwards [self_mem_nhdsWithin,he] with t ht h'
    have ht' : 0 < t := ht
    change (Q t)^d * (t⁻¹ * (Q t - top d)) ≤ g t
    rw [mul_left_comm,inv_mul_le_iff₀ ht']
    exact h'
  exact neg_of_mul_neg_right (he'.trans_lt hn) (Real.rpow_pos_of_pos hq d).le

def alphaD (E : Params → ℝ) (d : ℝ) := deriv (fun v => E (tilt d v)) 0

structure Up (c : Form d) (W : ℝ) where
  pos : 0 < W
  Q : Params × ℝ → ℝ
  qc : ContDiffAt ℝ 10 Q (ref d,0)
  q0 : Q (ref d,0) = top d
  flight : ∀ᶠ z in 𝓝 (ref d,(0:ℝ)), FromTop z.1 (c.enter W z) (Q z)
  entrance : ∀ᶠ z in 𝓝 (ref d,(0:ℝ)), z.1.δ = 0 →
    c.enter W z = (z.2 + c.f (z.1,W*exp (-c.H z)), W*exp (-c.H z)-1)
  enterC : ContinuousAt (c.enter W) (ref d,0)
  graph : W = arc d (c.f (ref d,W)) ∧ c.f (ref d,W) ∈ Ioo (-rad d) 0
  bound : ∀ᶠ α in 𝓝 (0:ℝ), 0 ≤ α →
    c.level α W ≤ -(rad d/2)*α*W^(d+1)
  nearby : ∀ᶠ v in 𝓝 W, v = arc d (c.f (ref d,v))

theorem up (c : Form d) : ∀ᶠ W in 𝓝[>] (0:ℝ), Nonempty (Up c W) := by
  have ht : Tendsto (fun W : ℝ => ((0:ℝ),W)) (𝓝[>] (0:ℝ)) (𝓝 (0,0)) :=
    tendsto_const_nhds.prodMk_nhds nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,c.stable_arc,
    (eventually_eventually_nhds.mpr (eventually_nhdsWithin_iff.mp c.stable_arc)).filter_mono
      nhdsWithin_le_nhds,c.enter_smooth.filter_mono nhdsWithin_le_nhds,
    ht.eventually (eventually_eventually_nhds.mpr c.level_bounds)] with W hp hg hn he hb
  have hw : 0 < W := hp
  obtain ⟨Q,hq,hc,hf⟩ := upper_flight c.small_d hg.2
  let g := fun z : Params × ℝ => (z.1,c.enter W z)
  have hgc : ContDiffAt ℝ 10 g (ref d,0) := contDiffAt_fst.prodMk he.1
  have eg : g (ref d,0) = (ref d,c.f (ref d,W),arc d (c.f (ref d,W))-1) := by
    unfold g
    rw [he.2.self_of_nhds rfl,c.H0]
    simp only [neg_zero,exp_zero,mul_one,zero_add]
    rw [← hg.1]
  rw [← eg] at hq hc hf
  refine ⟨⟨hw,Q ∘ g,(hc.of_le (by simp)).comp _ hgc,hq,
    hgc.continuousAt.eventually hf,he.2,he.1.continuousAt,hg,?_,?_⟩⟩
  · have ha : ContinuousAt (fun α => (α,W)) (0:ℝ) := by fun_prop
    exact (ha.eventually hb).mono fun _ h => (h hw).1
  · filter_upwards [hn,lt_mem_nhds hw] with v hv hpv
    exact (hv hpv).1

namespace Up
variable {c : Form d} (u : Up c W)

def E (p : Params) := u.Q (p,0)
lemma E0 : u.E (ref d) = top d := u.q0
lemma Ec : ContDiffAt ℝ 10 u.E (ref d) :=
  u.qc.comp _ (f := fun p : Params => (p,(0:ℝ))) (contDiffAt_id.prodMk contDiffAt_const)

lemma transverse : lastD u.Q (ref d,0) < 0 := by
  let v := fun t => W*exp (-c.H (ref d,t))
  let g := fun t => v t^d*(1+d)*(c.f (ref d,v t)+t/2)
  have hv : v 0 = W := by simp [v,c.H0]
  have ht : ContinuousAt (fun t : ℝ => (ref d,t)) 0 := by fun_prop
  have hc : ContinuousAt v 0 :=
    continuousAt_const.mul (Real.continuous_exp.continuousAt.comp (x := (0:ℝ))
      (f := fun t => -c.H (ref d,t)) (c.Hc.continuousAt.comp (x := (0:ℝ))
      (f := fun t => (ref d,t)) ht).neg)
  have htv : Tendsto v (𝓝 0) (𝓝 W) := by rw [← hv]; exact hc
  have hf : ContinuousAt (fun t => c.f (ref d,v t)) 0 := by
    have he : (fun t => c.f (ref d,v t)) =ᶠ[𝓝 0] (fun t => (c.enter W (ref d,t)).1 - t) := by
      filter_upwards [ht.eventually u.entrance] with t he
      rw [he rfl]
      exact (add_sub_cancel_left t _).symm
    exact ((u.enterC.comp ht).fst.sub continuousAt_id).congr_of_eventuallyEq he
  have hgc : ContinuousAt g 0 := (((Real.continuous_rpow_const c.small_d.1.le).continuousAt.comp
    hc).mul continuousAt_const).mul (hf.add (continuousAt_id.div_const _))
  refine height_decreases (Q := fun t => u.Q (ref d,t)) c.small_d u.q0
    (partial_last (n := 10) (by decide) u.qc) hgc ?_ ?_
  · unfold g
    rw [hv,zero_div,add_zero]
    have hd := c.small_d.1
    have hp := u.pos
    exact mul_neg_of_pos_of_neg (by positivity) u.graph.2.2
  · apply Eventually.filter_mono nhdsWithin_le_nhds
    filter_upwards [ht.eventually u.flight, ht.eventually u.entrance, htv.eventually u.nearby]
      with t hq he ha
    have heq := hq.energy_eq c.small_d
    rw [he rfl] at heq
    apply le_of_eq
    rw [heq]
    change energy d (t+c.f (ref d,v t)) (q (t+c.f (ref d,v t),v t-1)) = t*g t
    rw [energy,show q (t+c.f (ref d,v t),v t-1) = v t by simp [q]]
    unfold g
    rw [arc_eq c.small_d] at ha ⊢
    linear_combination (v t)^d * ha

lemma alpha_neg : alphaD u.E d < 0 := by
  let Q := fun v => u.E (tilt d v)
  have hd : DifferentiableAt ℝ Q 0 := by
    have hc : DifferentiableAt ℝ (tilt d) 0 := by unfold tilt; fun_prop
    exact (u.Ec.differentiableAt (by norm_num)).comp _ (f := tilt d) hc
  have hr := rad_pos c.small_d
  have hw := u.pos
  let C := -(rad d/2)*W^(d+1)
  refine height_decreases (Q := Q) (g := fun _ => C) c.small_d u.E0 hd.hasDerivAt
    continuousAt_const (mul_neg_of_neg_of_pos (by linarith) (by positivity)) ?_
  have ht : Tendsto (fun v => (tilt d v,(0:ℝ))) (𝓝[>] 0) (𝓝 (ref d,0)) :=
    ((tilt_cont d).continuousAt.continuousWithinAt).tendsto.prodMk_nhds tendsto_const_nhds
  filter_upwards [ht.eventually u.flight, ht.eventually u.entrance,self_mem_nhdsWithin,
    u.bound.filter_mono nhdsWithin_le_nhds] with v hv he hp hb
  have hpos : 0 < v := hp
  have heq := (FromTop.energy_bound (α := v) c.small_d hv).1 hpos.le
  rw [he rfl,c.H0,neg_zero,exp_zero,mul_one,zero_add] at heq
  have hq : q (c.f (tilt d v,W),W-1) = W := by simp [q]
  rw [hq] at heq
  exact heq.trans ((hb hpos.le).trans (le_of_eq (by unfold C; ring)))

end Up
end CrossZero.Saddle
