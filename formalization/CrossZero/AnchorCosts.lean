module

public import CrossZero.AnchorPassage

@[expose] public section

/-! With positive margins the physical high turn is open. The costs
are the two terms of the actual derivative comparison, on the same
ramified time coordinate. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Cusp.Anchor
open Horizontal UpperArc UpperArc.Peak
open Transition (uL uR L_pos R_pos μ)
variable {β γ h s t l u δ ε M : ℝ} {p : Settings} {z : Zoom}
  {ι : Type*} {F : Filter ι} {Z : ι → Zoom} {T H B D : ι → ℝ}
variable {B₀ : ℝ} {N J : ℕ} {b : Chart (outer B₀) (8+1)} {w : Weight b (N+1)}
  {c v a : ℝ} {f : Shot w c v 1 J} {g : Shot w c v (-1) J}

def scaledD (f : Shot w c v 1 J) (z : Zoom) :=
  (UpperArc.field c z).D (scaleD c z) (f.top (zoom z))

def left (f : Shot w c v 1 J) (z : Zoom) := costAt f z
def right (g : Shot w c v (-1) J) (z : Zoom) := costAt g (revZ z)

lemma actual (h₀ : Both f g (zoom z)) :
    scaledD f z = right g z - left f z + scaleD c z *
      (gapZ f g z * Peak.Z J z.2.2 + (f.logUnit (zoom z)-g.logUnit (UpperArc.swap (zoom z)))) := by
  rw [scaledD,← actual_zoom,h₀.comparison]
  have hh : right g z = g.slopeAction (scaleD c z) (UpperArc.swap (zoom z)) := by
    rw [← revZ_zoom];rfl
  rw [hh];rfl

namespace Approach
variable (e : Approach F Z (face β))
include e

lemma left_cost (f : Shot w c v 1 J) (hM : Fits B₀ 1 (-1)) (hβ : β < uL) :
    (∀ᶠ i in F, f.openAt (zoom (Z i))) ∧
      Tendsto (left f ∘ Z) F (𝓝 (ordinaryValue (face β,uL))) :=
  e.ordinary f hM (regular_left hβ)

lemma right_cost (g : Shot w c v (-1) J) (hM : Fits B₀ 1 (-1)) (hβ : -uR < β) :
    (∀ᶠ i in F, g.openAt (UpperArc.swap (zoom (Z i)))) ∧
      Tendsto (right g ∘ Z) F (𝓝 (ordinaryValue ((face β).flip,uR))) := by
  have he : pos (-(face β).flip.a) = uR := by rw [Settings.flip_a,neg_neg];rfl
  have hr := e.flip.ordinary g hM.neg (he.symm ▸ regular_right hβ)
  rw [he] at hr
  exact ⟨hr.1.mono fun i hi => by rw [← revZ_zoom];exact hi,hr.2⟩

lemma both (f : Shot w c v 1 J) (g : Shot w c v (-1) J)
    (hM : Fits B₀ 1 (-1)) (hβ : β ∈ domain) :
    ∀ᶠ i in F, Both f g (zoom (Z i)) := by
  filter_upwards [(e.left_cost f hM hβ.2).1,(e.right_cost g hM hβ.1).1,e.positive,e.point,
    e.coord.eventually f.nearby,((swap_t 1).comp e.coord).eventually g.nearby,
    e.coord.eventually (eventually_eventually_nhds.mpr (physical_eq f g))]
    with i hl hr hp ht hf hg he
  have hv := hf hp ht.2.2
  have hu := hg hp ht.2.2
  exact ⟨⟨hv.self_of_nhds.domain.mpr hl,hv⟩,⟨hu.self_of_nhds.domain.mpr hr,hu⟩,he⟩

lemma height (f : Shot w c v 1 J) : Tendsto (fun i => f.top (zoom (Z i))) F atTop := by
  apply tendsto_atTop.2
  intro M
  filter_upwards [e.positive,e.point,e.coord.eventually (f.high M)] with i hp ht hv
  exact (hv hp ht.2.2).1.le

lemma opened (h₀ : ∀ᶠ i in F, Both f g (zoom (Z i))) :
    ∀ᶠ i in F, (UpperArc.field c (Z i)).openTurn (f.top (zoom (Z i))) := by
  filter_upwards [e.positive,e.point,e.coord.eventually (Peak.open_near f g 0),h₀]
    with i hp ht hv hh
  rw [← actual_zoom]
  exact (hv hp ht.2.2).2.1.mpr hh

end Approach
end CrossZero.Cusp.Anchor
