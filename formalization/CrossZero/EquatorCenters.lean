module

public import CrossZero.EquatorBoundary

@[expose] public section

/-! The normalized numerator vanishes exactly on the physical
center axes. The positive reciprocal-height face is included. -/
noncomputable section
open Set Filter Topology Real
open scoped ContDiff
namespace CrossZero.UpperArc.Equator
open Horizontal Saddle
variable {a c v M s : ℝ} {K : Set BasePoint} {N : ℕ}
    {b : Chart K (8+1)} {w : Weight b (N+1)} {p : Settings} {x : Family}
variable {z : Zoom}
variable {f : Leg w c v a} {g : Leg w c v (-a)}
open Center
variable {A G α k : ℝ}

def Sector := {y : Triple | 0 < y.2 ∧ (y ∈ cone ∨ y.1 = (0,1))}

variable (f g)

lemma central_axis (ha : |a| < 2) :
    ∀ᶠ x in 𝓝 (basePt 1 0,a), Peak.inward x → central f g (((x,0),0),0) = 0 := by
  let i (x : Slice) : Data := (((x,0),0),0)
  have hi : ContinuousAt i (basePt 1 0,a) := by unfold i;fun_prop
  have ht := (Center.axis_c c a 1 0).tendsto
  rw [axis0] at ht
  have hz := hi.eventually ((chartZ_limit c a 1 0 0 0).eventually
    (sign f g (p := profile a 1 0 0) rfl rfl rfl))
  filter_upwards [hz,axis_exact f g ha,axis_pass f g ha,ht.eventually (open_near f g 0)]
    with x hx he hp ho hm
  have hZ : zoom (chartZ c (i x)) = Center.axis c x := by
    simp [i,chartZ,raw_eq,Center.axis]
  have hq : (field c (chartZ c (i x))).openTurn (height c (chartZ c (i x))) := by
    rw [← actual_zoom,height,hZ]
    exact (ho hm.1 hm.2).2.mp (hp hm)
  obtain ⟨e,he',hd⟩ := hx hm.1 (by rw [hZ];exact hm.1) hm.2 hq
  rw [← actual_zoom,height,hZ] at hd
  have hv := (he hm).2 1
  have h₁ := ((hasDerivAt_const _ (0:ℝ)).congr_of_eventuallyEq hv).deriv
  exact (mul_eq_zero.mp (hd.symm.trans h₁)).resolve_left he'.ne'

lemma central_zero (ha : |a| < 2) :
    ∀ᶠ x in 𝓝 (basePt 1 0,a), x.1 ∈ Sector → central f g (((x,0),0),0) = 0 := by
  have hi : ContinuousAt (fun x : Slice => (x.2,x.1.2)) (basePt 1 0,a) := by fun_prop
  filter_upwards [central_axis f g ha,hi.eventually (central_face f g)] with x hx hy hm
  rcases hm.2 with hp|hp
  · exact hx ⟨hp,hm.1⟩
  have he : x = (basePt 1 x.1.2,x.2) := Prod.ext (Prod.ext hp rfl) rfl
  conv_lhs => rw [he]
  change central f g (origin x.2 1 x.1.2 0 0,0) = 0
  simpa using hy hm.1 0 0

lemma central_symmetric (hm : f.U = g.U) (y : Triple) (G : ℝ) (hy : 0 < y.2) :
    central f g ((((y,0),G),0),0) = 0 :=
  symmetric_H f g hm (Peak.reflected_axis c y G) hy

end CrossZero.UpperArc.Equator
