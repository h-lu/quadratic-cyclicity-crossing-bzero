module

public import CrossZero.DoubleUnits

@[expose] public section

/-! A varying right cut evaluated at angular or radial coordinates.
The scalar tag is the product of the radial coordinate with the
transported weight. A positive tag realizes both original gates. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Double
open Horizontal Fiber Equator Pole
open Saddle hiding ref tip
variable {a c l u s t v β κ : ℝ} {p : Settings} {z : Plane} {x : Family}

variable {K : Set BasePoint} {b : Chart K (8+1)}
  {N : ℕ} {w : Weight b (N+1)} {U V m r e : ℝ} {g : Sector c κ} {d : g.Timing}
open Real
variable {f : Leg w c v 2}

abbrev hub (e : ℝ) : Family := (baseP,e)

structure Patch (d : g.Timing) (b : Chart K (8+1)) (v e : ℝ) where
  tag : Family → ℝ
  R : Family → ℝ
  M : Family → ℝ
  J : Family → ℝ
  H : Family → ℝ
  tc : ContDiffAt ℝ 10 tag (hub e)
  rc : ContDiffAt ℝ 10 R (hub e)
  jc : ContDiffAt ℝ 9 J (hub e)
  hc : ContDiffAt ℝ 8 H (hub e)
  zero : tag (hub e) = 0
  label : 0 ≤ R (hub e)
  law : ∀ᶠ x in 𝓝 (hub e), 0 < tag x →
    0 < R x ∧ HasDerivAt (fun t => tag (x.1,t)) (tag x/M x) x.2 ∧
    Motion (fun t => M (x.1,t)) (fun t => R (x.1,t)) (fun t => J (x.1,t)) x.2 ∧
    HasDerivAt (fun t => log (J (x.1,t))) (H x/M x) x.2 ∧
    (0 < x.1.m → Above (x.1.actual c).field
      (upperTurn x.1.δ (top c (x.1,d.τ (x.1,tag x))))
      (b.read c x.1 (x.1.m*R x) v))

namespace Patch
variable (h : Patch d b v e) (f)

def clock (x : Family) : Family := (x.1,h.tag x)
def Q (x : Family) := top c (d.turn (h.clock x))
def L (x : Family) := (d.left f).L (h.clock x)
def rate (x : Family) := (d.left f).rate (h.clock x)
def change (x : Family) := (d.left f).change (h.clock x)

lemma clock_c : ContDiffAt ℝ 10 h.clock (hub e) := contDiffAt_fst.prodMk h.tc
lemma clock0 : h.clock (hub e) = mark := Prod.ext rfl h.zero
lemma clock_t : Tendsto h.clock (𝓝 (hub e)) (𝓝 mark) := by
  rw [← h.clock0];exact h.clock_c.continuousAt

lemma L_c : ContDiffAt ℝ 10 (h.L f) (hub e) := by
  have hh : ContDiffAt ℝ 10 (d.left f).L mark := (d.left f).L_c
  rw [← h.clock0] at hh
  exact hh.comp _ (f := h.clock) h.clock_c
lemma rate_c : ContDiffAt ℝ 9 (h.rate f) (hub e) := by
  have hh : ContDiffAt ℝ 9 (d.left f).rate mark := (d.left f).rate_c
  rw [← h.clock0] at hh
  exact hh.comp _ (f := h.clock) (h.clock_c.of_le (by norm_num))
lemma change_c : ContDiffAt ℝ 8 (h.change f) (hub e) := by
  have hh : ContDiffAt ℝ 8 (d.left f).change mark := (d.left f).change_c
  rw [← h.clock0] at hh
  exact hh.comp _ (f := h.clock) (h.clock_c.of_le (by norm_num))

def active (x : Family) := 0 < x.1.m ∧ 0 < h.tag x
def moving (x : Family) := Moving w c v x.1.flip
    (fun t => h.Q (x.1,t)) (fun t => h.M (x.1,t))
    (fun t => h.L f (x.1,t)) (fun t => h.R (x.1,t))
    (fun t => h.rate f (x.1,t)) (fun t => h.J (x.1,t)) x.2
def pair (x : Family) := h.moving f x ∧
    HasDerivAt (fun t => log (h.rate f (x.1,t))) (h.change f x/h.M x) x.2 ∧
    HasDerivAt (fun t => log (h.J (x.1,t))) (h.H x/h.M x) x.2

lemma nearby (hr : Station w c v (-2) 1) :
    ∀ᶠ x in 𝓝 (hub e), h.active x → h.pair f x := by
  have ht := (continuousAt_fst.prodMk h.rc.continuousAt).eventually (hr.near h.label)
  filter_upwards [h.law,ht,h.clock_t.eventually (d.in_gate f),
    h.clock_t.eventually (d.descending f.station.exit.scale),
    h.clock_t.eventually (d.left f).motion] with x hx he hf hd hm ha
  obtain ⟨hp,hs,hj,hj',hq⟩ := hx ha.2
  obtain ⟨_,hl,hl'⟩ := hm ha.2
  obtain ⟨a,ha',hd'⟩ := hd ha.1 ha.2
  have hg := he ha.1 hp _ (hq ha.1)
  have hs' : 0 < h.tag x := ha.2
  refine ⟨⟨⟨hf ha.1 ha.2,?_⟩,⟨hj.clock,hl.speed,?_⟩,hj,?_⟩,?_,hj'⟩
  · rw [Settings.flip_flip]
    exact hg
  · refine (hl.deriv.comp x.2 (h := fun t => h.tag (x.1,t)) hs).congr_deriv ?_
    change (h.L f x*h.rate f x/h.tag x)*(h.tag x/h.M x) = h.L f x*h.rate f x/h.M x
    field_simp
  · exact ⟨_,mul_neg_of_neg_of_pos ha' (div_pos hs' hj.clock),
      hd'.comp x.2 (h := fun t => h.tag (x.1,t)) hs⟩
  · refine (hl'.comp x.2 (h := fun t => h.tag (x.1,t)) hs).congr_deriv ?_
    change h.change f x/h.tag x*(h.tag x/h.M x) = h.change f x/h.M x
    field_simp

lemma near (hr : Station w c v (-2) 1) :
    ∀ᶠ x in 𝓝 (hub e), h.active x → ∀ᶠ y in 𝓝 x, h.pair f y := by
  filter_upwards [eventually_eventually_nhds.mpr (h.nearby f hr),h.tc.eventually (by simp)]
    with x hx hc ha
  filter_upwards [hx,hc.continuousAt.eventually (lt_mem_nhds ha.2),
    continuousAt_fst.fst.fst.eventually (lt_mem_nhds ha.1)] with y hy ht hp
  exact hy ⟨hp,ht⟩

lemma high (hc : 0 < c) (L : ℝ) : ∀ᶠ x in 𝓝 (hub e), h.active x →
    L < h.Q x ∧ (x.1.flip.actual c).regular (h.Q x) :=
  (h.clock_t.eventually (d.high L hc)).mono fun _ hx ha => hx ha.1 ha.2

end Patch
end CrossZero.UpperArc.Double
