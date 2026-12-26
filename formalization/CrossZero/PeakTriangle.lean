module

public import CrossZero.PeakSymmetry
public import CrossZero.PeakAxis
public import CrossZero.OrdinaryProfile

@[expose] public section

/-! Exact vanishing of both signed endpoints and the mixed
coefficient on the second centre locus. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Peak
open Horizontal Saddle
variable {a c v : ℝ} {K : Set BasePoint} {J N : ℕ}
  {b : Chart K (8+1)} {w : Weight b (N+1)} {x : Family}
variable {p : Settings} {z : Zoom}

open Center

def onAxis (c : ℝ) (x : Slice) := normalized c x.1 x.2 0 0 0
def reverse (x : Slice) : Slice := (x.1,-x.2)

lemma zoom_onAxis (c : ℝ) (x : Slice) : zoom (onAxis c x) = axis c x := by
  simp only [onAxis,raw_eq,mul_zero,axis]

lemma rev_onAxis (c : ℝ) (x : Slice) : revZ (onAxis c x) = onAxis c (reverse x) := by
  simp [revZ,swap,reverse,onAxis,normalized,normal,Settings.flip,Settings.m,Settings.a,Settings.k,
    Settings.b,Settings.g,Settings.δ]

lemma endpoint_zero (f : Shot w c v a J) :
    ∀ᶠ x in 𝓝 (basePt (-1) 0,a), x.1 ∈ cone → f.endpoint (onAxis c x) = 0 := by
  filter_upwards [f.star_axis] with x hx hm
  obtain ⟨he,h,_⟩ := hx hm
  change Triangle c (axis c x).1 (info c x).2.1 (info c x).2.2.1 (larger c x) at h
  have hz : b.speedIn c ((axis c x).1,larger c x) = 0 := by
    rw [Chart.speedIn_exact _ _ _ h.sign.le,h.low,h.drift,h.poly]
    ring
  have hs : zoom ((onAxis c x).1,(onAxis c x).2.1,larger c x) = ((axis c x).1,larger c x) := by
    have hp := congrArg Prod.fst (zoom_onAxis c x)
    exact Prod.ext hp rfl
  have hr : 0 < (onAxis c x).1 := hm
  rw [Shot.endpoint,Shot.starY,zoom_onAxis,he,w.reduced_eq _ f.exit.scale hr _ h.sign.le,
    Weight.reciprocal,hs,hz,zero_div,zero_div]

lemma mixed_zero (f : Shot w c v a J) (g : Shot w c v (-a) J) :
    ∀ᶠ x in 𝓝 (basePt (-1) 0,a), inward x → mixed f g (onAxis c x) = 0 := by
  have ht : Tendsto reverse (𝓝 (basePt (-1) 0,a)) (𝓝 (basePt (-1) 0,-a)) := by
    unfold reverse;exact continuousAt_fst.prodMk continuousAt_snd.neg
  filter_upwards [axis_both f g,axis_exact f g,endpoint_zero f,
    ht.eventually (endpoint_zero g)] with x hb he h₁ h₂ hm
  let z := onAxis c x
  have hh : Both f g (zoom z) := by rw [show zoom z = axis c x from zoom_onAxis c x];exact hb hm
  have hr : 0 < z.1 := hm.1
  obtain ⟨d,hd,hg⟩ := hh.numerator_sign hr
  rw [← actual_zoom,show zoom z = axis c x from zoom_onAxis c x,
    ((he hm).2 (scaleD c z)).deriv_eq,deriv_const] at hg
  have hv := (mul_eq_zero.mp hg.symm).resolve_left hd.ne'
  have hv₁ : f.endpoint z = 0 := h₁ hm.1
  have hv₂ : g.endpoint (revZ z) = 0 := by
    rw [show revZ z = _ from rev_onAxis c x]
    exact h₂ hm.1
  have hf : 0 < f.powZ z := f.weight_pos hh.left.good.time
  have hj : 0 < g.powZ (revZ z) := by
    rw [Shot.powZ,revZ_zoom]
    exact g.weight_pos hh.right.good.time
  simp only [expand,hv₁,hv₂,mul_zero,zero_mul,_root_.sub_zero,zero_add] at hv
  exact (mul_eq_zero.mp hv).resolve_left (mul_pos hj hf).ne'

end CrossZero.UpperArc.Peak
