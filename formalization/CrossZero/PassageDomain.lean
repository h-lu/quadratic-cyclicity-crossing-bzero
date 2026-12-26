module

public import CrossZero.StableBarrier

@[expose] public section

/-! The side of the upper critical height containing all nearby periodic orbits. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Saddle
open Power.Negative

variable {d W : ℝ} {c : Form d}

def Closes (p : Params) (Q : ℝ) := ∃ Γ, IsPeriodicOrbit p.field Γ ∧ Qmax Γ = Q

def Allowed (c : Form d) (W : ℝ) := ∀ᶠ z in 𝓝 (ref d,(0:ℝ)),
  ∀ Q, 2*W < Q → FromTop z.1 (c.enter W z) Q → Closes z.1 Q → 0 < z.2

theorem allowed (c : Form d) : ∀ᶠ W in 𝓝[>] (0:ℝ), Allowed c W := by
  have hv : Tendsto (fun W => (ref d,(2:ℝ)*W)) (𝓝[>] 0) (𝓝 (ref d,0)) := by
    simpa using ((show Continuous (fun W : ℝ => (ref d,2*W)) by fun_prop).tendsto (0:ℝ)
      |>.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
  have ht : Tendsto (fun W => (ref d,(0:ℝ),W)) (𝓝[>] (0:ℝ)) (𝓝 (origin d)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds nhdsWithin_le_nhds)
  have hn : c.f (ref d,0) < 0 := by rw [c.f0]; exact neg_neg_of_pos (rad_pos c.small_d)
  filter_upwards [self_mem_nhdsWithin,
    hv.eventually (eventually_eventually_nhds.mpr c.wall),
    hv.eventually (c.fc.eventually (by norm_num)),
    hv.eventually (c.fc.continuousAt.eventually (gt_mem_nhds hn)),
    ht.eventually c.on_line,
    ht.eventually (eventually_eventually_nhds.mpr c.right),
    c.enter_smooth.filter_mono nhdsWithin_le_nhds] with W hw hwall hfc hneg hline hi he
  have hp : 0 < W := hw
  have h1 : ContinuousAt (fun z : Params × ℝ => (z.1,2*W)) (ref d,0) :=
    continuousAt_fst.prodMk continuousAt_const
  have h2 : ContinuousAt (fun z : Params × ℝ => c.f (z.1,2*W)*(2*W)+z.1.δ) (ref d,0) := by
    have hh : ContinuousAt (fun z : Params × ℝ => c.f (z.1,2*W)) (ref d,0) :=
      ContinuousAt.comp (g := c.f) (f := fun z : Params × ℝ => (z.1,2*W))
        (x := (ref d,0)) hfc.continuousAt h1
    unfold Params.δ; fun_prop
  have h3 : c.f (ref d,2*W)*(2*W)+(ref d).δ < 0 := by
    rw [show (ref d).δ = 0 from rfl,add_zero]
    exact mul_neg_of_neg_of_pos hneg (by positivity)
  let g := fun z : Params × ℝ => (z.1,z.2,W*Real.exp (-c.H z))
  have hg : ContinuousAt g (ref d,0) :=
    continuousAt_fst.prodMk (continuousAt_snd.prodMk
      (continuousAt_const.mul (Real.continuous_exp.continuousAt.comp c.Hc.continuousAt.neg)))
  have eg : g (ref d,0) = (ref d,0,W) := by simp [g,c.H0]
  have hq : q (c.enter W (ref d,0)) < 2*W := by
    rw [c.enter_zero,hline rfl]
    simp only [q]
    linarith
  rw [← eg] at hi
  filter_upwards [h1.eventually hwall,h2.eventually (gt_mem_nhds h3),
    (continuous_q.continuousAt.comp he.1.continuousAt).eventually (gt_mem_nhds hq),
    hg.eventually hi] with z hw' hn' hq' he' Q hQ hf hc
  obtain ⟨Γ,hΓ,htop⟩ := hc
  obtain ⟨T,hT,γ,hγ,h0,hend,_⟩ := hf
  have hm : c.enter W z ∈ Γ := by
    rw [← h0]
    exact hγ.meets hΓ (right_mem_Icc.mpr hT.le) (by rw [hend]; exact hΓ.upper_mem htop)
  have hx := c.wall_cross hw' (by positivity) hn' hΓ hm hq' (hΓ.above_iff.mpr (htop.symm ▸ hQ))
  have heq : (c.enter W z).1 - c.f (z.1,q (c.enter W z)) = z.2 := by
    have eh : c.xx (g z)-c.f (z.1,c.vv (g z)) = z.2 := congrArg (fun a : State => a.2.1) he'
    have eq : q (c.enter W z) = c.vv (g z) := by
      change 1+(c.vv (g z)-1) = _
      ring
    rw [eq]
    exact eh
  exact heq ▸ sub_pos.mpr hx

theorem Gap.domain {u : Up c W} (g : Gap u) (ha : Allowed c W) (hw : 2*W < top d) :
    ∀ᶠ z in 𝓝 (tip d), Closes z.1 z.2 → z.2 < u.E z.1 := by
  filter_upwards [g.flies,g.spec,g.tends.eventually ha,
    (show ContinuousAt (fun z : Params × ℝ => z.2) (tip d) by fun_prop).eventually
      (lt_mem_nhds hw)] with z hf h ht hq hz
  have hp := ht _ hq hf hz
  rw [h.2.1] at hp
  exact sub_pos.mp (pos_of_mul_pos_left hp h.2.2.le)

end CrossZero.Saddle
