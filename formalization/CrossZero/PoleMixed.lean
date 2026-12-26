module

public import CrossZero.PoleAxis

@[expose] public section

/-! Exact vanishing of the coefficient of the ramified power.
The derivative identity is used only on genuine open turns. -/
noncomputable section
open Set Filter Topology Real
open scoped ContDiff
namespace CrossZero.UpperArc.Pole
open Horizontal Equator
open Saddle hiding ref tip
open Peak (turnY turnY_c)
variable {a c v M s l : ℝ} {K : Set BasePoint} {N J : ℕ}
    {b : Chart K (8+1)} {w : Weight b (N+1)} {p : Settings} {x : Family}
variable (f : Leg w c v a) (g : Shot w c v (-a) l J)
variable {z : Zoom}
open Center

lemma mixed_zero : ∀ᶠ x in 𝓝 (basePt 1 0,a), Peak.inward x → mixed f g (Peak.onAxis c x) = 0 := by
  have ht : Tendsto Peak.reverse (𝓝 (basePt 1 0,a)) (𝓝 (basePt 1 0,-a)) := by
    unfold Peak.reverse;exact continuousAt_fst.prodMk continuousAt_snd.neg
  have hz := (Center.axis_c c a 1 0).tendsto
  rw [axis0] at hz
  have hh : Tendsto (Peak.onAxis c) (𝓝 (basePt 1 0,a)) (𝓝 ((0:ℝ),Center.profile a 1 0 0,0)) := by
    have hv : ContinuousAt (Peak.onAxis c) (basePt 1 0,a) :=
      (chartZ_c c a 1 0 0 0 1).continuousAt.comp (x := (basePt 1 0,a))
        (f := fun x : Slice => (((x,0),0),0)) (by fun_prop)
    have he : Peak.onAxis c (basePt 1 0,a) = (0,Center.profile a 1 0 0,0) := chartZ_origin ..
    rwa [← he]
  filter_upwards [axis_pass f g,axis_exact f g,ht.eventually g.endpoint_zero,
    hz.eventually (open_near f g 0),hh.eventually (sign f g rfl rfl rfl)]
    with x hb he h₁ ho hv hm
  have hr : 0 < (Peak.onAxis c x).1 := hm.1
  have hh' := hv hr
  rw [← actual_zoom,Peak.zoom_onAxis] at hh'
  obtain ⟨e,hp,hd⟩ := hh' hm.1 hm.2 ((ho hm.1 hm.2).2.mp (hb hm))
  have h₂ : g.endpoint (revZ (Peak.onAxis c x)) = 0 := by
    rw [Peak.rev_onAxis];exact h₁ hm.1
  rw [((he hm).2 1).deriv_eq,deriv_const,comparison,h₂,neg_zero,zero_add] at hd
  have hw : 0 < g.powZ (revZ (Peak.onAxis c x)) := by
    rw [Shot.powZ,revZ_zoom,Peak.zoom_onAxis]
    exact g.weight_pos hm.2
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hd.symm).resolve_left hp.ne')).resolve_left hw.ne'

end CrossZero.UpperArc.Pole
