module

public import CrossZero.PeakSlope

@[expose] public section

/-! The comparison in the saddle chart has a common logarithmic contribution,
even when either termination is arbitrarily close to the turn. -/
noncomputable section
open Set Filter Topology Real
open scoped ContDiff
namespace CrossZero.UpperArc.Peak
open Horizontal Saddle
variable {a c v : ℝ} {K : Set BasePoint} {n J N : ℕ}
  {b : Chart K (n+1)} {w : Weight b (N+1)} {x : Family}

structure Both (f : Shot w c v a J) (g : Shot w c v (-a) J) (x : Family) : Prop where
  left : f.Live x
  right : g.Live (swap x)
  same : ∀ᶠ y in 𝓝 x, g.physical (swap y) = swap (f.physical y)

def gap (f : Shot w c v a J) (g : Shot w c v (-a) J) (p : Settings) :=
  g.u.expo p.flip - f.u.expo p

def Z (J : ℕ) (t : ℝ) := -(J:ℝ)*log t

variable {f : Shot w c v a J} {g : Shot w c v (-a) J}

lemma swap_t (a : ℝ) : Tendsto swap (𝓝 (ref a,0)) (𝓝 (ref (-a),0)) := by
  simpa only [ref,swap_limit] using (swap_c (r := 1)).continuous.tendsto (atLimit a (-1),0)

lemma physical_eq (f : Shot w c v a J) (g : Shot w c v (-a) J) :
    ∀ᶠ x in 𝓝 (ref a,(0:ℝ)), g.physical (swap x) = swap (f.physical x) := by
  filter_upwards [continuousAt_fst.eventually (f.e.reflect g.e)] with x hx
  simp only [Shot.physical,swap,Cap.height,turnY,hx]

lemma both_near (f : Shot w c v a J) (g : Shot w c v (-a) J) :
    ∀ᶠ x in 𝓝 (ref a,(0:ℝ)), 0 < x.1.m → 0 < x.2 →
      ((x.1.actual c).passes (f.top x) ↔ Both f g x) ∧
      ((x.1.actual c).passes (f.top x) ↔ 0 < f.tail x ∧ 0 < g.tail (swap x)) := by
  filter_upwards [f.nearby,(swap_t a).eventually g.nearby,
    eventually_eventually_nhds.mpr (physical_eq f g)] with x hx hy he hm ht
  have hp : (x.1.actual c).passes (f.top x) ↔ _ := passes c (f.physical x)
  rw [hp,← he.self_of_nhds]
  exact ⟨⟨fun h => ⟨⟨h.1,hx hm ht⟩,⟨h.2,hy hm ht⟩,he⟩,fun h => ⟨h.left.1,h.right.1⟩⟩,
    and_congr (hx hm ht).self_of_nhds.positive (hy hm ht).self_of_nhds.positive⟩

namespace Both
variable (h : Both f g x)
include h

lemma near : ∀ᶠ y in 𝓝 x, Both f g y := by
  filter_upwards [h.left.near,(swap_c (r := 1)).continuous.continuousAt.eventually h.right.near,
    eventually_eventually_nhds.mpr h.same] with y hl hr he
  exact ⟨hl,hr,he⟩

lemma same_top : g.top (swap x) = f.top x := by
  rw [Shot.top,h.same.self_of_nhds];rfl

lemma passes' : (x.1.actual c).passes (f.top x) := by
  apply (passes c (f.physical x)).mpr
  rw [← h.same.self_of_nhds]
  exact ⟨h.left.1,h.right.1⟩

lemma value : (x.1.actual c).f (f.top x) =
    (b.floor c x.1-b.floor c x.1.flip) + (f.tail x-g.tail (swap x)) := by
  rw [Params.f,right_eq c x,h.left.value,← h.same_top,h.right.value]
  unfold swap
  ring

lemma derivative (d : ℝ) : (x.1.actual c).D d (f.top x) =
    g.slopeAction d (swap x)-f.slopeAction d x+d*(f.logSpeed x-g.logSpeed (swap x)) := by
  have hl := h.left.log_identity d
  have hr := h.right.log_identity d
  have hs := h.right.slope_neg
  rw [h.same_top] at hr hs
  rw [Params.D,right_eq c x,← neg_div_neg_eq,
    Real.log_div (neg_pos.mpr h.left.slope_neg).ne' (neg_pos.mpr hs).ne',mul_sub,hl,hr]
  simp only [Shot.factor,swap,Settings.flip_m]
  ring

lemma comparison (d : ℝ) : (x.1.actual c).D d (f.top x) =
    g.slopeAction d (swap x)-f.slopeAction d x+d*(gap f g x.1*Z J x.2+
      (log (f.U x)-log (g.U (swap x)))) := by
  rw [h.derivative,h.left.log_formula,h.right.log_formula,gap,Z]
  unfold swap
  ring

end Both
end CrossZero.UpperArc.Peak
