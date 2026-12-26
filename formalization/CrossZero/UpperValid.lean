module

public import CrossZero.UpperNormal

@[expose] public section

/-! A common section for a neighbourhood of regular limiting turns. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.UpperArc.Section
open Horizontal
variable {n : ℕ} {K : Set BasePoint} {z : Plane} {c a k s T M : ℝ} {b : Chart K n}

def near (b : Chart K n) (c : ℝ) (p : Settings) (z : Plane) :=
  ∀ᶠ x : Settings × Plane in 𝓝 (p,z), b.Valid (encode c x.1 x.2)

lemma near.here {p : Settings} (h : near b c p z) : b.Valid (encode c p z) :=
  h.self_of_nhds

lemma inside (hM : 1 ≤ M) (hp : ‖atLimit a k‖ < M) (hz : z.1 < 0) :
    atFoot (atLimit a k,ratio z) ∈ interior (outer M) := by
  have hr := ratio_pos hz
  apply Horizontal.inner
  rw [mem_closedBall_zero_iff,Prod.norm_def,Prod.norm_def]
  refine max_le hp.le (max_le ?_ ?_)
  · simp only [atFoot,m_limit,zero_mul,norm_zero]
    linarith
  · change ‖(1:ℝ)/(1+ratio z)‖ ≤ M
    rw [Real.norm_of_nonneg (by positivity)]
    exact (div_le_one_of_le₀ (by linarith) (by positivity)).trans hM

set_option maxHeartbeats 800000 in
lemma at_end (b : Chart (outer M) n) (hM : 1 ≤ M) (hp : ‖atLimit a k‖ < M)
    (h : Regular k T) :
    ∀ᶠ c in 𝓝[>] (0:ℝ), near b c (atLimit a k) (trace a k T (root a k (E k T))) := by
  let p := atLimit a k
  let z := trace a k T (root a k (E k T))
  have hz := h.trace_left a (root_pos a k h.E_pos)
  have hc' := (encode_c (r := 1) 0 p hz).continuousAt.comp
    (x := ((0:ℝ),p,z)) (f := Prod.snd) continuousAt_snd
  have hc : ContinuousAt (fun x : ℝ × Settings × Plane => encode x.1 x.2.1 x.2.2) (0,p,z) :=
    continuousAt_fst.prodMk hc'.snd
  have hi := hc.tendsto
  have hv : verticalScale z = 0 := by simp [z,verticalScale,h.trace_end]
  change Tendsto _ _ (𝓝 ((0:ℝ),atFoot (p,ratio z),verticalScale z)) at hi
  rw [hv] at hi
  have he := hi.eventually (b.valid_at (inside hM hp hz))
  have ht : Tendsto (fun c : ℝ => (c,p,z)) (𝓝[>] 0) (𝓝 (0,p,z)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (continuousAt_id.prodMk continuousAt_const)
  filter_upwards [ht.eventually (eventually_eventually_nhds.mpr he)] with c hc'
  exact (show ContinuousAt (fun x : Settings × Plane => (c,x)) (p,z) by fun_prop).eventually hc'

def endpointTime (q : Triple) := root q.1.1 q.1.2 (E q.1.2 q.2)
def embed (q : Triple) := atLimit q.1.1 q.1.2

@[fun_prop] lemma embed_c {r : ℕ∞ω} : ContDiff ℝ r embed := by unfold embed atLimit;fun_prop

lemma tube {q : Triple} {P : Quad → Prop}
    (hc : ContinuousAt endpointTime q) (h : ∀ᶠ x in 𝓝 (q,endpointTime q), P x) :
    ∀ᶠ x : Quad in 𝓝 (q,endpointTime q), ∀ t ∈ Icc x.2 (endpointTime x.1), P (x.1,t) := by
  obtain ⟨r,hr,hi⟩ := Metric.eventually_nhds_iff.mp h
  have ht := (hc.comp (x := (q,endpointTime q)) (f := Prod.fst) continuousAt_fst).eventually
    (ball_mem_nhds _ hr)
  filter_upwards [ht,ball_mem_nhds (q,endpointTime q) hr] with x hx hx' t htx
  rw [mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,abs_lt] at hx'
  rw [Real.dist_eq,abs_lt] at hx
  apply hi
  rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,abs_lt]
  exact ⟨hx'.1,hx'.2.1.trans_le (sub_le_sub htx.1 le_rfl), (sub_le_sub htx.2 le_rfl).trans_lt hx.2⟩

lemma near_end (h : Regular k T)
    (he : near b c (atLimit a k) (trace a k T (root a k (E k T)))) :
    ∀ᶠ x : Quad in 𝓝 (((a,k),T),root a k (E k T)),
      ∀ t ∈ Icc x.2 (endpointTime x.1), near b c (embed x.1) (draw (x.1,t)) := by
  apply tube (q := ((a,k),T)) (P := fun x => near b c (embed x.1) (draw x)) (h.root_c a 0).continuousAt
  have hc := ((root_spec a k h.E_pos).1.draw_c T 0).continuousAt
  have hi := (embed_c (r := 1)).continuous.continuousAt.comp
    (x := (((a,k),T),root a k (E k T))) (f := Prod.fst) continuousAt_fst
  exact (hi.prodMk hc).eventually (eventually_eventually_nhds.mpr he)

end CrossZero.UpperArc.Section
