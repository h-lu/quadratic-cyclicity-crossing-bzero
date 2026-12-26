module

public import CrossZero.CentralLanding

@[expose] public section

/-! The last fixed section U=1. Its inverse chart sends v=0 to
the actual invariant graph. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Horizontal
open Fiber Saddle
variable {a k c w : ℝ} {n : ℕ} {K : Set BasePoint} {p : Settings} {b : Chart K n}

def atLimit (a k : ℝ) : Settings := ((0,a),(k,0),(0,0))

@[simp] lemma m_limit (a k : ℝ) : (atLimit a k).m = 0 := rfl
@[simp] lemma actual_limit (a k c : ℝ) : (atLimit a k).actual c = 0 := by
  simp [Settings.actual,atLimit,Settings.m,Settings.a,Settings.b,Settings.k,Settings.g,Settings.δ,
    Prod.ext_iff]

@[fun_prop] lemma actual_c {r : ℕ∞ω} (c : ℝ) :
    ContDiff ℝ r (fun p : Settings => p.actual c) := by
  unfold Settings.actual Settings.m Settings.a Settings.b Settings.k Settings.g Settings.δ
  fun_prop

lemma ray_c {r : ℕ∞ω} (h : p.m+1 ≠ 0) : ContDiffAt ℝ r (fun z : Settings => ray z 1) p := by
  unfold ray Settings.m
  fun_prop (disch := exact h)

def exitSection (c : ℝ) (x : Settings × ℝ) : State := (c,ray x.1 1,x.2)

lemma section_c {r : ℕ∞ω} (c : ℝ) (h : p.m+1 ≠ 0) (w : ℝ) :
    ContDiffAt ℝ r (exitSection c) (p,w) :=
  contDiffAt_const.prodMk (((ray_c (r := r) h).comp (p,w) (f := Prod.fst) contDiffAt_fst).prodMk contDiffAt_snd)

structure Exit (b : Chart K n) (c : ℝ) (p : Settings) : Prop where
  scale : 0 < c
  center : p.m = 0
  base : p.actual c = 0
  inverse : ∀ᶠ x : Settings × ℝ in 𝓝 (p,0), b.Valid (exitSection c x)
  graph : ∀ᶠ z in 𝓝 p, b.back (c,ray z 1,0) = (c,ray z 1,Horizontal.graph b.A (c,ray z 1))

theorem exits (b : Chart K n) (h : ray (atLimit a k) 1 ∈ interior K) :
    ∀ᶠ c in 𝓝[>] (0:ℝ), Exit b c (atLimit a k) := by
  let p := atLimit a k
  have hc : ContinuousAt (fun q : ℝ × Settings × ℝ => exitSection q.1 q.2) (0,p,0) :=
    continuousAt_fst.prodMk
      (((ray_c (r := 1) (p := p) (by simp [p])).continuousAt.comp
        (x := ((0:ℝ),p,(0:ℝ))) (f := fun q : ℝ × Settings × ℝ => q.2.1)
        continuousAt_snd.fst).prodMk continuousAt_snd.snd)
  have hu : ∀ᶠ z : ℝ × Settings × ℝ in 𝓝 (0,p,0), b.Valid (exitSection z.1 z.2) :=
    hc.eventually (b.valid_at h)
  let j (q : ℝ × Settings) : Point := (q.1,ray q.2 1)
  have hj : ContinuousAt j (0,p) :=
    continuousAt_fst.prodMk ((ray_c (r := 1) (p := p) (by simp [p])).continuousAt.comp
      (x := ((0:ℝ),p)) (f := Prod.snd) continuousAt_snd)
  have hg : ContinuousAt (fun q : ℝ × Settings => (q.1,ray q.2 1,graph b.A (j q))) (0,p) :=
    continuousAt_fst.prodMk (hj.snd.prodMk
      ((graph_c b.coeff_c).continuous.continuousAt.comp (f := j) hj))
  have he : ∀ᶠ z : ℝ × Settings in 𝓝 (0,p), b.back (z.1,ray z.2 1,0) =
      (z.1,ray z.2 1,graph b.A (z.1,ray z.2 1)) := by
    have ht := hg.tendsto
    simp only [j,graph_zero] at ht
    filter_upwards [ht.eventually (b.valid_at h)] with z hz
    simpa using hz.left
  have hp : Tendsto (fun c : ℝ => (c,p,(0:ℝ))) (𝓝[>] 0) (𝓝 (0,p,0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (continuousAt_id.prodMk continuousAt_const)
  have hq : Tendsto (fun c : ℝ => (c,p)) (𝓝[>] 0) (𝓝 (0,p)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (continuousAt_id.prodMk continuousAt_const)
  filter_upwards [self_mem_nhdsWithin,hp.eventually (eventually_eventually_nhds.mpr hu),
    hq.eventually (eventually_eventually_nhds.mpr he)] with c hc hi he'
  refine ⟨hc,rfl,actual_limit _ _ _,?_,?_⟩
  · exact (show ContinuousAt (fun x : Settings × ℝ => (c,x)) (p,0) by fun_prop).eventually hi
  · exact (show ContinuousAt (fun x : Settings => (c,x)) p by fun_prop).eventually he'

namespace Exit
variable (e : Exit b c p)
include e

lemma plus : p.m+1 = 1 := by rw [e.center,zero_add]

lemma back_base : b.back (c,ray p 1,0) = (c,ray p 1,0) := by
  have hδ : p.δ = 0 := congrArg Params.δ e.base
  rw [e.graph.self_of_nhds]
  simp [Horizontal.graph,value,pre,ray,hδ]

lemma read_base : b.read c p 1 0 = (-1/c,-1) := by
  rw [Chart.read,e.back_base]
  simp [plane]

lemma section_base : b.back (exitSection c (p,0)) = (c,ray p 1,0) := e.back_base

lemma section_right : ∀ᶠ x in 𝓝 (p,(0:ℝ)), b.rect (b.back (exitSection c x)) = exitSection c x :=
  e.inverse.mono fun _ h => h.right

lemma back_c : ContDiffAt ℝ (n+1:ℕ) (fun x => b.back (exitSection c x)) (p,0) :=
  e.inverse.self_of_nhds.reverse.comp (f := exitSection c) _ (section_c _ (by rw [e.plus];norm_num) _)

end Exit
end CrossZero.Horizontal
