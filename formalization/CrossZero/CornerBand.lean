module

public import CrossZero.CornerOuter

@[expose] public section

/-! Coordinate intervals of the original return test. An open
terminal turn gives passage throughout the whole inward interval. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Corner
open Horizontal Fiber Saddle
variable {c s t u v a w κ y : ℝ} {p : Settings} {x : Family} {z : Zoom}

variable {K : Set BasePoint} {N : ℕ} {b : Chart K (8+1)}
  {W : Weight b (N+1)} {M : ℝ}
open Peak (atTime)

namespace Pair
variable (h : Pair W c v)
variable {ε l r : ℝ} {p₀ : Params}

def range (z : Zoom) (ε : ℝ) := Ioo (h.e.edge (zoom z).1) ε

structure Band (z : Zoom) (ε : ℝ) : Prop where
  scale : 0 < z.1
  height : 0 < (zoom z).1.m
  motion : ∀ t ∈ h.range z ε, h.moving ((zoom z).1,t)
  regular : ∀ t ∈ h.range z ε, (UpperArc.field c z).regular (h.level z t)

namespace Band
variable {h : Pair W c v} (k : h.Band z ε)
include k

lemma turn (hu : u ∈ h.range z ε) : ∃ a < 0, HasDerivAt (h.level z) a u :=
  (k.motion u hu).height
lemma diff (hu : u ∈ h.range z ε) : DifferentiableAt ℝ (h.level z) u :=
  (k.turn hu).choose_spec.2.differentiableAt
lemma slope (hu : u ∈ h.range z ε) : deriv (h.level z) u < 0 :=
  (k.turn hu).choose_spec.2.deriv.trans_lt (k.turn hu).choose_spec.1

lemma anti : StrictAntiOn (h.level z) (h.range z ε) :=
  strictAntiOn_of_deriv_neg (convex_Ioo _ _)
    (fun _ hu => (k.diff hu).continuousAt.continuousWithinAt)
    (fun _ hu => k.slope (interior_subset hu))

lemma open_interval (hl : l ∈ h.range z ε) (hr : r ∈ h.range z ε)
    (ho : (UpperArc.field c z).passes (h.level z l)) :
    ∀ u ∈ Icc l r, (UpperArc.field c z).openTurn (h.level z u) := by
  have hi : Icc l r ⊆ h.range z ε := Icc_subset_Ioo hl.1 hr.2
  rw [← actual_zoom] at ho ⊢
  have ha (t) (ht : t ∈ Icc l r) := k.regular t (hi ht)
  simp only [← actual_zoom] at ha
  exact Moving.interior (p := (zoom z).1) (q := h.level z)
    (m := fun t => h.m ((zoom z).1,t)) (y := fun t => h.L ((zoom z).1,t))
    (z := fun t => h.R ((zoom z).1,t)) (u := fun t => h.lrate ((zoom z).1,t))
    (j := fun t => h.rrate ((zoom z).1,t)) (fun t ht => k.motion t (hi ht)) ha ho

lemma valid (hl : l ∈ h.range z ε) (hr : r ∈ h.range z ε)
    (ho : (UpperArc.field c z).passes (h.level z l)) (hu : u ∈ Icc l r) :
    h.valid (atTime z u) :=
  ⟨⟨k.scale,k.height,hl.1.trans_le hu.1⟩,k.open_interval hl hr ho _ hu⟩

lemma span (hl : l ∈ h.range z ε) (hr : r ∈ h.range z ε)
    (ho : (UpperArc.field c z).passes (h.level z l)) (ht : t ∈ Icc l r)
    (hz : (UpperArc.field c z).D 1 (h.level z t) = 0)
    (hc : Peak.Prefix ((UpperArc.field c z).D 1) (UpperArc.field c z).signedPhase (h.level z r)) :
    Span ((UpperArc.field c z).D 1) (h.level z) (UpperArc.field c z).signedPhase l t r :=
  ⟨ht.1,ht.2,hc,hz,fun _ hu => k.turn (Icc_subset_Ioo hl.1 hr.2 hu),
   fun _ hu => ((k.open_interval hl hr ho _ hu).D_smooth 1).here.differentiableAt (by simp)⟩

end Band

lemma bands {ι : Type*} {F : Filter ι} {Z : ι → Zoom}
    (ht : Tendsto (fun i => (zoom (Z i)).1) F (𝓝 origin))
    (hp : ∀ᶠ i in F, 0 < (Z i).1 ∧ 0 < (zoom (Z i)).1.m) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ᶠ i in F, h.Band (Z i) ε := by
  filter_upwards [strip (h.motion.and h.gates),self_mem_nhdsWithin] with ε hh hε
  change 0 < ε at hε
  filter_upwards [ht.eventually hh,hp] with i hi he
  have hs (t) (hu : t ∈ h.range (Z i) ε) : t ∈ Icc (-ε) (3*ε) :=
    ⟨(neg_nonpos.mpr hε.le).trans ((le_max_left ..).trans hu.1.le),by linarith [hu.2]⟩
  refine ⟨he.1,he.2,fun t hu => (hi t (hs t hu)).1 ⟨he.2,hu.1⟩,fun t hu => ?_⟩
  rw [← actual_zoom]
  exact ((hi t (hs t hu)).2 ⟨he.2,hu.1⟩).2.1

end Pair
end CrossZero.UpperArc.Corner
