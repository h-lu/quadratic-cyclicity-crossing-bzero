module

public import CrossZero.PoleTransit

@[expose] public section

/-! On the true centre axis the angular equilibrium is a constant
solution, hence its outgoing branch lies on the invariant line. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Pole
open Horizontal Fiber Equator
open Saddle hiding ref tip
variable {a c l u s t v τ β : ℝ} {p : Settings} {z : Plane} {x : Family}
variable {r : Root c a l}

lemma exact_slope (h : Triangle c p τ β l) (ht : 0 < τ)
    (hs : 0 < slope c p) (hk : p.k = slope c p*H c p) :
    slope c p = τ := by
  have hp : 0 < 1+(c*p.m)^2*(slope c p+τ) := by positivity
  apply sub_eq_zero.mp
  apply mul_right_cancel₀ hp.ne'
  unfold H at hk
  linear_combination h.high-hk

lemma corner (h : Triangle c p τ β l) :
    (β*l-l^2)*(1+2*(c*p.m)^2*τ) = τ := by
  apply mul_left_cancel₀ (pow_ne_zero 2 h.scale.ne')
  rw [← mul_assoc,← h.poly,h.corner]

lemma axis (h : Triangle c p τ β l) (hs : slope c p = τ) :
    edge c p (1/l) = 0 ∧ ∀ t, loss c p t (1/l) = 0 := by
  have hl := h.sign
  have hB : Peak.B c p = (c*p.m)^2*(β*l-l^2) := by rw [Peak.B,h.poly];ring
  have hb : Peak.b c p = (c*p.m)^2*β := by rw [Peak.b,h.low];ring
  have hd : Peak.d c p = 0 := by simp [Peak.d,h.drift]
  constructor
  · rw [edge,H,hs,hB,h.trace]
    field_simp
    linear_combination -(corner h)
  intro t
  rw [loss,hs,hb,hd,h.trace]
  field_simp
  linear_combination -(corner h)

namespace Branch
variable (g : Branch r) {U : ℝ}

def out (U : ℝ) (x : Family) := loc c x.1 (U,g.angle (x.1,U,x.2))

lemma triangle : ∀ᶠ U in 𝓝[>] (0:ℝ), ∀ᶠ x in 𝓝 (Triangle.start a 1 l),
    Triangle.On c x.1 x.2 → barrier x.2.1 x.2.2.2 (g.out U (x.1,0)) = 0 := by
  have ht : Tendsto (fun U : ℝ => (ref a,U)) (𝓝[>] 0) (𝓝 (tip a)) :=
    tendsto_const_nhds.prodMk_nhds nhdsWithin_le_nhds
  have hi : ContinuousAt (fun x : Triangle.Info => (x.1,1/x.2.2.2)) (Triangle.start a 1 l) :=
    continuousAt_fst.prodMk (continuousAt_const.div continuousAt_snd.snd.snd r.ray.pos.ne')
  filter_upwards [self_mem_nhdsWithin,ht.eventually (eventually_eventually_nhds.mpr g.line)]
    with U hu hU
  have hpos : 0 < U := hu
  have hq : Tendsto (fun x : Triangle.Info => (x.1,U)) (𝓝 (Triangle.start a 1 l)) (𝓝 (ref a,U)) :=
    continuousAt_fst.prodMk continuousAt_const
  have hp : Tendsto (@Prod.fst Settings Triangle.Data) (𝓝 (Triangle.start a 1 l)) (𝓝 (ref a)) :=
    continuousAt_fst
  filter_upwards [hq.eventually hU,hi.eventually r.unique,hp.eventually (slope_ok c a),
    continuousAt_snd.fst.eventually (lt_mem_nhds (a := 0) (by exact one_pos))]
    with x hg he hs ht hx
  have h : Triangle c x.1 x.2.1 x.2.2.1 x.2.2.2 := hx
  have hτ := exact_slope h ht hs.1 hs.2
  obtain ⟨h₁,h₂⟩ := axis h hτ
  have hl : r.E x.1 = 1/x.2.2.2 := he.mp h₁
  have hg' : g.g (x.1,U) = 1/x.2.2.2 := (hg (fun t => by rw [hl];exact h₂ t)).trans hl
  simp only [out,loc,angle,proj,hg',_root_.sub_zero,barrier,hτ]
  have hn := h.sign
  field_simp
  ring

end Branch
end CrossZero.UpperArc.Pole
