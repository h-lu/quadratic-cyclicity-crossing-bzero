module

public import CrossZero.LoopApprox

@[expose] public section

/-! The closed outgoing axis in a saddle chart. All points are
read in the original plane whenever the scale is positive. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff unitInterval
namespace CrossZero.UpperArc.Peak.Frame
open Horizontal Transition
variable {a c U ε : ℝ} {e : Cap c a} {p : Settings} {J : ℕ}
    {x : Family} (u : Frame e)

def state (z : Node) := u.lift z.1 z
def axis (p : Settings) (l : ℝ) := u.state (p,l,0)
def wing (p : Settings) (U : ℝ) : Orbit := u.axis p '' Icc 0 U

def Safe (z : Node) := u.Valid z ∧ 0 < u.rate z ∧
  (0 < z.1.m → ContinuousAt u.state z)

lemma safe (hc : 0 < c) : ∀ᶠ z in 𝓝 (tip a), u.Safe z := by
  have hr := u.rate0.trans_gt (div_pos (pos_pos _) (pos_pos _))
  have ht : Tendsto footY (𝓝 (tip a)) (𝓝 (ref a,0)) :=
    (footY_c (n := 1)).continuous.continuousAt
  filter_upwards [u.valid hc,u.rate_c.continuousAt.eventually (lt_mem_nhds hr),
    u.back_c.eventually (by simp),
    (ht.comp u.back_t).eventually (e.height_c.eventually (by simp))]
    with z hz hr' hb hh
  refine ⟨hz,hr',fun hm => ?_⟩
  have hy : ContinuousAt u.level z := hh.continuousAt.comp
    (f := fun z => footY (u.back z)) ((footY_c (n := 1)).continuous.continuousAt.comp
      (f := u.back) hb.continuousAt)
  have hp := (sq_nonneg _).trans_lt hz.1
  have hd : ContinuousAt (fun z : Node => d c z.1) z := by
    unfold d Settings.m Settings.δ;fun_prop
  have hm' : ContinuousAt (fun z : Node => c*z.1.m) z := by unfold Settings.m;fun_prop
  have h := mul_pos hc hm
  exact (((hb.continuousAt.snd.snd.neg.sub (hd.div hy hp.ne')).div hm' h.ne').prodMk
    ((hy.div (hm'.pow 2) (pow_ne_zero _ h.ne')).sub continuousAt_const))

def AxisSafe (p : Settings) (U : ℝ) := ∀ l ∈ Icc 0 U, u.Safe (p,l,0)

lemma axis_safe (hc : 0 < c) :
    ∀ᶠ U in 𝓝[>] (0:ℝ), ∀ᶠ p in 𝓝 (ref a), u.AxisSafe p U := by
  obtain ⟨d,hd,hs⟩ := Metric.eventually_nhds_iff.mp (u.safe hc)
  filter_upwards [Ioo_mem_nhdsGT hd] with U hu
  filter_upwards [Metric.ball_mem_nhds (ref a) hd] with p hp l hl
  apply hs
  rw [tip,Prod.dist_eq]
  change max (dist p (ref a)) (dist (l,(0:ℝ)) (0,0)) < d
  refine max_lt hp ?_
  rw [Prod.dist_eq,dist_self,Real.dist_eq,_root_.sub_zero,abs_of_nonneg hl.1]
  exact max_lt (hl.2.trans_lt hu.2) hd

lemma axis_start (hc : 0 < c) :
    ∀ᶠ p in 𝓝 (ref a), 0 < p.m →
      u.axis p 0 = upperTurn p.δ (e.E p/(c*p.m)^2) := by
  have ht : Tendsto (fun p => (p,(0:ℝ),(0:ℝ))) (𝓝 (ref a)) (𝓝 (tip a)) :=
    continuousAt_id.prodMk continuousAt_const
  have he := e.smooth.continuousAt.eventually (lt_mem_nhds (e.atRef.trans_gt one_pos))
  filter_upwards [ht.eventually u.backward,he] with p hp hE hm
  have hh : u.rect (p,0,0) = (p,0,0) := by
    simp [Wings.rect,footY,u.right.zero,u.left.zero]
  rw [hh] at hp
  rw [axis,state,lift,plane,hp,e.tip_original hc hm (by simpa [Cap.height] using hE)]
  simp [Cap.height]

variable {u}

lemma AxisSafe.axis_c (h : u.AxisSafe p U) (hm : 0 < p.m) :
    ContinuousOn (u.axis p) (Icc 0 U) := by
  intro l hl
  exact ((h l hl).2.2 hm).comp (f := fun t => (p,t,(0:ℝ)))
    (continuousAt_const.prodMk (continuousAt_id.prodMk continuousAt_const)) |>.continuousWithinAt

lemma AxisSafe.compact (h : u.AxisSafe p U) (hm : 0 < p.m) :
    IsCompact (u.wing p U) :=
  isCompact_Icc.image_of_continuousOn (h.axis_c hm)

end CrossZero.UpperArc.Peak.Frame
