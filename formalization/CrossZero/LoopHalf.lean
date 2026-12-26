module

public import CrossZero.LoopLaunch

@[expose] public section

/-! Continue a limiting axis to the first bottom hit. For moving
turns the same cut recovers the whole half of the periodic image,
and the true hitting height converges to the limiting one. -/
noncomputable section
open Set Filter Topology
namespace CrossZero
namespace Transition

def Half (p : Params) (Q : ℝ) (P : ℝ → Params) (Y : ℝ → ℝ) (F : Filter ℝ) :=
  ∃ b S, Bottom b ∧ Past p.field (upperTurn p.δ Q) b S ∧ IsCompact S ∧
    Tendsto (fun i => (P i).FL (Y i)) F (𝓝 (q b)) ∧
    Converges (fun i => part (P i) (Y i)) F S

lemma bottom_velocity {p : Params} {z : Plane} (hk : p.k ≤ 0) (hz : Bottom z) :
    0 < (p.field.eval z).1 := by
  rw [Params.field,Y_eval]
  simp only [hz.1,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero]
  have hn := mul_nonpos_of_nonpos_of_nonneg hk (sq_nonneg (q z))
  have hy := hz.2
  linarith

lemma AboveTrace.above {X : QuadField} {z w : Plane} {S : Orbit}
    (h : AboveTrace X z w S) : UpperArc.Above X z w := by
  obtain ⟨R,hR,γ,hγ,hz,hw,hn,_⟩ := h
  exact ⟨R,hR,γ,hγ,hz,hw,hn⟩

lemma Half.congr {p : Params} {Q : ℝ} {P P' : ℝ → Params} {Y Y' : ℝ → ℝ} {F : Filter ℝ}
    (h : Half p Q P Y F) (hp : P =ᶠ[F] P') (hy : Y =ᶠ[F] Y') : Half p Q P' Y' F := by
  obtain ⟨b,S,hb,hs,hc,ht,ha⟩ := h
  refine ⟨b,S,hb,hs,hc,ht.congr' ?_,fun ε he => ?_⟩
  · filter_upwards [hp,hy] with i h₁ h₂
    rw [h₁,h₂]
  filter_upwards [hp,hy,ha ε he] with i h₁ h₂ h₃
  rwa [← h₁,← h₂]

end Transition
namespace UpperArc.Peak.Frame
open Horizontal Transition
variable {a c U : ℝ} {e : Cap c a} {p : Settings} {J : ℕ}
    {u : Frame e} {F : Filter ℝ} {x : ℝ → Family}

def heightAt (e : Cap c a) (J : ℕ) (x : Family) :=
  (e.E x.1-x.2^J)/(c*x.1.m)^2

def Follows (e : Cap c a) (J : ℕ) (p : Settings) :=
  ∀ {F : Filter ℝ} {x : ℝ → Family}, Tendsto x F (𝓝 (p,0)) → (∀ᶠ i in F, 0 < (x i).2) →
    Half (p.actual c) (e.E p/(c*p.m)^2)
      (fun i => (x i).1.actual c) (fun i => heightAt e J (x i)) F

theorem Launch.follows (v : u.Launch J U) (hc : 0 < c) (hu : 0 < U) :
    ∀ᶠ p in 𝓝 (ref a), 0 < p.m → (p.actual c).k ≤ 0 →
      CrossZero.Clear (p.actual c).field (u.axis p U) → u.AxisSafe p U → Follows e J p := by
  have ht : Tendsto (fun p => (p,(0:ℝ))) (𝓝 (ref a)) (𝓝 (ref a,0)) :=
    continuousAt_id.prodMk continuousAt_const
  filter_upwards [v.at_axis,u.axis_start hc,ht.eventually (eventually_eventually_nhds.mpr v.transit)]
    with p hp hs hf hm hk hcl hsaf F x hx hy
  let w : Initial := ((p.actual c).field,u.axis p U)
  let d := fun i => (((x i).1.actual c).field,u.state ((x i).1,U,v.outgoing (x i)))
  have hw : Tendsto d F (𝓝 w) := by
    have hv := ((hsaf U (right_mem_Icc.mpr hu.le)).2.2 hm).tendsto
    exact (Params.field_continuous.continuousAt.tendsto.comp
      (((actual_c (r := 1) c).continuous.tendsto p).comp hx.fst_nhds)).prodMk_nhds
      (hv.comp (hx.fst_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds (hp.2.comp hx))))
  have hd := (bottom_velocity hk hcl.reaches.spec.2.1).ne'
  obtain ⟨hc',he⟩ := hcl.smooth hd
  have hr := hw.eventually he
  have hseg := ((hx.eventually hf).and ((hx.fst_nhds.fst_nhds.fst_nhds.eventually
    (lt_mem_nhds hm)).and hy)).mono fun i h => h.1 h.2.1 h.2.2
  have hleg := (hsaf.past hc hm hu).leg hcl.reaches
  rw [hs hm] at hleg
  refine ⟨_,_,hcl.reaches.spec.2.1,hleg,(hsaf.compact hm).union (leg_compact hcl.reaches),
    ?_,fun ε hε => ?_⟩
  · apply (continuous_q.continuousAt.tendsto.comp (hc'.continuousAt.snd.tendsto.comp hw)).congr'
    filter_upwards [hr,hseg] with i hi hi'
    obtain ⟨S,ha,_⟩ := hi'
    rw [Params.FL,Params.arrival,Params.shot,one_smul]
    exact congrArg q (ha.above.hit hi.reaches).symm
  filter_upwards [hr,hseg,(hp.1.comp hx).eventually (hsaf.compare hm hε),
    hw.eventually (leg_compare hcl hd hε)] with i hi hi' h₁ h₂
  obtain ⟨S,ha,hb⟩ := hi'
  change Mutual (leg _ (turn (e := e) J (x i))) _ _
  rw [ha.join hi.reaches]
  rw [Function.comp_apply,v.fixed] at h₁
  exact (h₁ S hb).union h₂

end UpperArc.Peak.Frame
end CrossZero
