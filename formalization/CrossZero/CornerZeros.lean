module

public import CrossZero.CornerBounded
public import CrossZero.PeakTriangle

@[expose] public section

/-! The roots at both ends on the centre locus occur on the
exact sections used for differentiation. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Corner
open Horizontal Fiber Saddle
variable {c s t u v a w κ y : ℝ} {p : Settings} {x : Family} {z : Zoom}

variable {K : Set BasePoint} {N : ℕ} {b : Chart K (8+1)}
  {W : Weight b (N+1)} {M : ℝ}
open Peak (atTime)

open Center
open Peak (onAxis zoom_onAxis adjustTime)
namespace Pair
variable (h : Pair W c v)
variable {l τ β : ℝ} {i : Slice}

include h in
lemma reduced_at_root (hr : 0 < z.1) (hl : Triangle c (zoom z).1 τ β l) :
    W.reduced c (fixedV v) (z.1,z.2.1,l) = 0 := by
  have hz : b.speedIn c ((zoom z).1,l) = 0 := by
    rw [Chart.speedIn_exact _ _ _ hl.sign.le,hl.low,hl.drift,hl.poly]
    ring
  have hs : zoom (z.1,z.2.1,l) = ((zoom z).1,l) := rfl
  rw [W.reduced_eq _ h.scale hr _ hl.sign.le,Weight.reciprocal,hs,hz,zero_div,zero_div]

lemma ρ_axis : ∀ᶠ i in 𝓝 mid, i.1 ∈ cone → h.ρ (onAxis c i) = 0 := by
  filter_upwards [h.marks] with i hi hm
  obtain ⟨τ,β,l,hh⟩ := hi hm
  have h₁ : zoom (atTime (onAxis c i) 0) = ((axis c i).1,0) :=
    by
      have he := congrArg Prod.fst (zoom_onAxis c i)
      exact Prod.ext he rfl
  have h₂ : Triangle c (zoom (revZ (onAxis c i))).1 τ β l := by
    rw [revZ_zoom,zoom_onAxis];exact hh.line
  rw [ρ,radial,h₁,hh.right]
  exact h.reduced_at_root (z := revZ (onAxis c i)) hm h₂

def edgeTime (z : Zoom) := h.e.τ (zoom z).1
def edgeValue (z : Zoom) := h.pl (atTime z (h.edgeTime z))

lemma edge_zero : ∀ᶠ i in 𝓝 mid, i.1 ∈ cone → 0 < h.edgeTime (onAxis c i) →
    h.edgeValue (onAxis c i) = 0 := by
  filter_upwards [h.marks] with i hi hm hp
  obtain ⟨τ,β,l,hh⟩ := hi hm
  have h₁ : zoom (atTime (onAxis c i) (h.edgeTime (onAxis c i))) =
      ((axis c i).1,h.e.τ (axis c i).1) := by
    have he := congrArg Prod.fst (zoom_onAxis c i)
    exact Prod.ext he (congrArg h.e.τ he)
  rw [edgeTime,zoom_onAxis] at hp
  have hl := hh.left_root hp
  rw [← zoom_onAxis c i] at hl
  rw [edgeValue,pl,h₁,← zoom_onAxis c i]
  exact h.reduced_at_root (z := onAxis c i) hm hl

end Pair
end CrossZero.UpperArc.Corner
