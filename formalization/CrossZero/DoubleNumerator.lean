module

public import CrossZero.DoubleFront
public import CrossZero.OrientationField

@[expose] public section

/-! The cross-multiplied derivative of the real test in the
double charts. The dilation coordinates use the original left field. -/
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
namespace Patch
variable (h : Patch d b v e) (f) {z : Zoom}

def focus (z : Zoom) := swap (zoom z)
def enabled (z : Zoom) := 0 < z.1 ∧ h.active (focus z)
def height (z : Zoom) := h.Q (focus z)
def left (z : Zoom) := w.reduced c (fixedV v) (z.1,z.2.1,h.L f (focus z))
def right (z : Zoom) (w : Weight b (N+1)) := w.reduced c (fixedV v) (z.1,z.2.1.flip,h.R (focus z))
def numerator (z : Zoom) :=
  sectionN (scaleD c z) (h.left f z) (h.right z w) (h.rate f (focus z)) (h.J (focus z))
    (h.change f (focus z)) (h.H (focus z))

@[fun_prop] lemma focus_c {n : ℕ∞ω} : ContDiff ℝ n focus := swap_c.comp zoom_c

lemma focus0 (hd : p.δ = 0) (hk : p.k = 1) (ha : p.a = 2) :
    focus (0,p,e) = hub e := by
  rw [focus,zoom_zero hd,hk,ha];exact swap_limit ..

lemma original (z : Zoom) : (focus z).1.flip.actual c = UpperArc.field c z := by
  rw [focus,show (swap (zoom z)).1 = (zoom z).1.flip from rfl, Settings.flip_flip,actual_zoom]

lemma gate_deriv (hr : Station w c v (-2) 1) (hi : 0 < z.1) (hg : ∀ᶠ y in 𝓝 (focus z), h.pair f y)
    (ho : (UpperArc.field c z).openTurn (h.height z)) :
    ∃ a > 0, deriv ((UpperArc.field c z).D 1) (h.height z) = a * h.numerator f z := by
  let x := focus z
  have ht : ContinuousAt (fun t : ℝ => (x.1,t)) x.2 := by fun_prop
  have hu := hg.self_of_nhds
  have hv : ∀ᶠ s in 𝓝 x.2, h.moving f (x.1,s) :=
    (ht.eventually hg).mono fun _ hh => hh.1
  have hc := f.station.exit.scale
  have hδ : 0 < scaleD c z := pow_pos (mul_pos hc hi) _
  have he := hu.1.gates
  have h₁ : h.left f z = cap w c v (scaleD c z) x.1.flip (h.L f x) := by
    have hh : x.1.flip = (zoom z).1 := Settings.flip_flip _
    rw [hh];exact w.reduced_eq _ hc hi _ he.left.sign.le
  have h₂ : h.right z w = cap w c v (scaleD c z) x.1.flip.flip (h.R x) := by
    rw [Settings.flip_flip]
    rw [right,w.reduced_eq _ hr.exit.scale hi _ he.right.sign.le]
    have hh := congrArg Prod.fst (revZ_zoom (z.1,z.2.1,h.R x))
    exact congrArg (fun p => cap w c v (scaleD c z) p (h.R x)) hh
  rw [← original z] at ho ⊢
  obtain ⟨a,hp,ha'⟩ := Moving.gradient
    (p := x.1.flip) (q := fun t => h.Q (x.1,t)) (m := fun t => h.M (x.1,t))
    (y := fun t => h.L f (x.1,t)) (z := fun t => h.R (x.1,t))
    (u := fun t => h.rate f (x.1,t)) (j := fun t => h.J (x.1,t))
    (α := h.change f x) (β := h.H x) hv ho hδ hu.2.1 hu.2.2
  rw [Params.D_deriv_factor] at ha'
  refine ⟨a/scaleD c z,div_pos hp hδ,?_⟩
  rw [numerator,h₁,h₂,div_mul_eq_mul_div,eq_div_iff hδ.ne',mul_comm _ (scaleD c z)]
  exact ha'

lemma sign (hr : Station w c v (-2) 1) (hd : p.δ = 0) (hk : p.k = 1) (ha : p.a = 2) :
    ∀ᶠ z in 𝓝 ((0:ℝ),p,e), h.enabled z → (UpperArc.field c z).openTurn (h.height z) →
      ∃ a > 0, deriv ((UpperArc.field c z).D 1) (h.height z) = a * h.numerator f z := by
  have ht := (focus_c (n := 1)).continuous.tendsto ((0:ℝ),p,e)
  rw [focus0 hd hk ha] at ht
  filter_upwards [ht.eventually (h.near f hr)] with z hz hh ho
  exact h.gate_deriv f hr hh.1 (hz hh.2) ho

end Patch
end CrossZero.UpperArc.Double
