module

public import CrossZero.CuspPeakClosed

@[expose] public section

/-! The same two tests in the singular corner. Both sides use the
same height chart and the same clock, including its vanishing factor. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Cusp
open Horizontal UpperArc UpperArc.Corner
variable {K : Set BasePoint} {N : ℕ} {b : Chart K (8+1)} {W : Weight b (N+1)}
  {p : Settings} {c a k v r θ t y l : ℝ} {z : Zoom} {x : Foot}
  {ι : Type*} {F : Filter ι} {Z : ι → Zoom} {T : ι → ℝ}
  {h : Pair W c v}
variable {U : Ultrafilter Record} {V : Record → Ultrafilter Record}
  {w : Record} {I : Filter Record} {A : Record → Zoom} {M : ℝ}
open Peak (atTime)

def cornerRate (h : Pair W c v) (x : Foot) := h.rrate (UpperArc.swap x)

@[simp] lemma cornerRate_swap (h : Pair W c v) (x : Foot) :
    cornerRate h (UpperArc.swap x) = h.rrate x := by simp [cornerRate]

lemma inlet_gate {q : ℝ} (hg : Gate W c v p q y) : Inlet W c v (p,y) :=
  ⟨hg.active,hg.regular,hg.sign,hg.range,hg.tail_c⟩

structure CornerCheck (h : Pair W c v) (z : Zoom) : Prop where
  gates : Gates W c v (zoom z).1 (h.Q (zoom z)) (h.L (zoom z)) (h.R (zoom z))
  probe : Probe W c v h.L (cornerR h) h.lrate (cornerRate h) h.Q z
  top : ContinuousAt h.Q (zoom z)

lemma swap_cont {R : Foot → ℝ} (hr : ContinuousAt R x) :
    ContinuousAt (fun y => R (UpperArc.swap y)) (UpperArc.swap x) := by
  have hc : ContinuousAt R (UpperArc.swap (UpperArc.swap x)) := by rwa [swap_twice]
  exact hc.comp (f := UpperArc.swap) (swap_c (r := 1)).continuous.continuousAt

lemma corner_check (h : Pair W c v) (hd : p.δ = 0) (hk : p.k = 0) (ha : p.a = 1) :
    ∀ᶠ z in 𝓝 ((0:ℝ),p,(0:ℝ)), h.live (zoom z) → CornerCheck h z := by
  have ht := Pair.zoom_t hd hk ha
  filter_upwards [ht.eventually h.gates,ht.eventually (corner_height h),ht.eventually h.nearby,
    ht.eventually (h.L_c.eventually (by simp)),ht.eventually (h.R_c.eventually (by simp)),
    ht.eventually (h.lrate_c.eventually (by simp)),ht.eventually (h.rrate_c.eventually (by simp))]
    with z hg hc hm hL hR hu hj hx
  obtain ⟨hi,hq,_⟩ := hg hx
  have hv := hm hx
  have hh := hv.self_of_nhds
  refine ⟨hi,probe_of_inlets (inlet_gate hi.left) ?_ hL.continuousAt (swap_cont hR.continuousAt)
    hu.continuousAt (swap_cont hj.continuousAt) hh.left.speed ?_ ?_ ?_,(hc hx).continuousAt⟩
  · rw [cornerR_swap];exact inlet_gate hi.right
  · rw [cornerRate_swap];exact hh.right.speed
  · rw [← actual_zoom,cornerR_swap];exact (hi.open_iff hq).symm.trans hi.domain
  intro ho
  rw [← actual_zoom] at ho ⊢
  let x := zoom z
  have hs : Tendsto (fun t : ℝ => (x.1,t)) (𝓝 x.2) (𝓝 x) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  rw [lowerJ,cornerR_swap,cornerRate_swap]
  exact Moving.test (q := fun t => h.Q (x.1,t))
    (m := fun t => h.m (x.1,t)) (y := fun t => h.L (x.1,t)) (z := fun t => h.R (x.1,t))
    (u := fun t => h.lrate (x.1,t)) (j := fun t => h.rrate (x.1,t)) (hs.eventually hv) ho 1

end CrossZero.Cusp
