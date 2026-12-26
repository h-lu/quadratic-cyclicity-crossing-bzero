module

public import CrossZero.PoleComparison
public import CrossZero.PeakTriangle

@[expose] public section

/-! At the centre, the right label is strictly above the larger
positive root and the reflected polynomial on the left is positive. -/
noncomputable section
open Set Filter Topology Real
open scoped ContDiff
namespace CrossZero.UpperArc.Pole
open Horizontal Equator
open Saddle hiding ref tip
open Peak (turnY turnY_c)
variable {a c v M s l : ℝ} {K : Set BasePoint} {N J : ℕ}
    {b : Chart K (8+1)} {w : Weight b (N+1)} {p : Settings} {x : Family}
variable {z : Zoom}
open Center

lemma reflects {τ β y : ℝ} (h : Triangle c p τ β l) (hc : 0 < c)
    (hτ : 0 < τ) (hb : 0 < β) (hy : 0 < y) (b : Chart K (8+1)) :
    allowed b c p.flip (p.flip.m*y) 1 := by
  intro u hu
  have hm := h.scale
  have hp := (mul_pos hm hy).trans_le hu.1
  have hg : 0 < p.g := pos_of_mul_pos_left (h.corner.trans_gt (by positivity)) (by positivity)
  have he := pi_factor b.A c (ray_physical p.flip u) (add_pos hm hp).ne'
  change b.pi (c,Horizontal.ray p.flip u) =
    c^2*(u^2-p.flip.b*u+p.flip.g+c*p.flip.δ*u^2*(p.flip.m+u)*piFactor b.A (c,Horizontal.ray p.flip u)) at he
  rw [Chart.heightSpeed,he,Settings.flip_b,Settings.flip_g,Settings.flip_δ,h.low,h.drift,
    neg_zero,mul_zero,zero_mul,zero_mul,zero_mul,add_zero,neg_mul,sub_neg_eq_add]
  positivity

namespace Shot
variable (f : Shot w c v a l J)

lemma star_axis : ∀ᶠ x in 𝓝 (basePt 1 0,a), x.1 ∈ cone →
    f.f.star (Center.axis c x).1 = larger c x ∧
    Triangle.On c (info c x).1 (info c x).2 ∧
    0 < 2*larger c x-Center.β c x ∧ 0 < (info c x).2.1 ∧ 0 < Center.β c x := by
  have ht := info_t c 0 f.e.ray.toRay f.e.ray.gap
  have hg : ContinuousAt (fun y : Triangle.Info => 2*y.2.2.2-y.2.2.1) (Triangle.start a 1 l) := by fun_prop
  have hh : 0 < 2*l- -a := by rw [sub_neg_eq_add];exact f.e.ray.gap
  have hn : 0 < -a := by
    have h₁ := f.e.ray.root
    unfold cubic at h₁
    apply pos_of_mul_pos_left _ f.e.ray.pos.le
    nlinarith
  filter_upwards [ht.eventually f.f.aligned,triangle_axis c 0 f.e.ray.toRay f.e.ray.gap,
    ht.eventually (hg.eventually (lt_mem_nhds hh)),ht.snd_nhds.fst_nhds.eventually (lt_mem_nhds one_pos),
    ht.snd_nhds.snd_nhds.fst_nhds.eventually (lt_mem_nhds hn)] with x hx hi hp hτ hb hm
  exact ⟨hx (hi hm),hi hm,hp,hτ,hb⟩

lemma endpoint_zero : ∀ᶠ x in 𝓝 (basePt 1 0,a), x.1 ∈ cone →
    f.endpoint (Peak.onAxis c x) = 0 := by
  filter_upwards [f.star_axis] with x hx hm
  obtain ⟨he,h,_⟩ := hx hm
  change Triangle c (Center.axis c x).1 (info c x).2.1 (info c x).2.2.1 (larger c x) at h
  have hz : b.speedIn c ((Center.axis c x).1,larger c x) = 0 := by
    rw [Chart.speedIn_exact _ _ _ h.sign.le,h.low,h.drift,h.poly]
    ring
  have hs : zoom ((Peak.onAxis c x).1,(Peak.onAxis c x).2.1,larger c x) = ((Center.axis c x).1,larger c x) :=
    by
      have ht := congrArg Prod.fst (Peak.zoom_onAxis c x)
      exact Prod.ext ht rfl
  have hr : 0 < (Peak.onAxis c x).1 := hm
  rw [endpoint,starY,Peak.zoom_onAxis,he,w.reduced_eq _ f.station.exit.scale hr _ h.sign.le,
    Weight.reciprocal,hs,hz,zero_div,zero_div]

end Shot

variable (f : Leg w c v a) (g : Shot w c v (-a) l J)

include f g in
lemma open_near (L : ℝ) : ∀ᶠ x in 𝓝 (tip a), 0 < x.1.m → 0 < x.2 →
    L < height c J x ∧ ((x.1.actual c).passes (height c J x) ↔
      (x.1.actual c).openTurn (height c J x)) := by
  filter_upwards [(Branch.turn_t a g.power).eventually (high f.station.exit.scale a L),near f g]
    with x hx hy hm hs
  obtain ⟨h₁,h₂⟩ := hx hm (pow_pos hs J)
  exact ⟨h₁,(hy hm hs).gates.open_iff h₂⟩

include f g in
lemma axis_pass : ∀ᶠ x in 𝓝 (basePt 1 0,a), Peak.inward x →
    ((Center.axis c x).1.actual c).passes (height c J (Center.axis c x)) := by
  have ht := (Center.axis_c c a 1 0).tendsto
  rw [axis0] at ht
  have hv : ContinuousAt (fun x : Slice => (x.1,-x.2)) (basePt 1 0,a) := by fun_prop
  filter_upwards [ht.eventually (near f g),hv.eventually g.star_axis,
    ht.eventually ((swap_t a).eventually (g.f.smooth.continuousAt.eventually (lt_mem_nhds g.f.positive)))]
    with x hx he hp hm
  obtain ⟨hl,hh,hm',hτ,hβ⟩ := he hm.1
  rw [← show (swap (Center.axis c x)).1 = (Center.axis c (x.1,-x.2)).1 by rw [axis_swap]] at hl
  have H : Triangle c ((Center.axis c x).1.flip) (info c (x.1,-x.2)).2.1
      (Center.β c (x.1,-x.2)) (larger c (x.1,-x.2)) := by
    change Triangle c (swap (Center.axis c x)).1 _ _ _
    rw [axis_swap];exact hh
  have hj : larger c (x.1,-x.2) < g.L (swap (Center.axis c x)) := by
    rw [Shot.L,hl]
    exact lt_add_of_pos_right _ (mul_pos (g.weight_pos hm.2) hp)
  have hu := (hx hm.1 hm.2).gates
  apply hu.domain.mpr
  have hi := reflects H hu.left.scale hτ hβ hu.left.sign b
  rw [Settings.flip_flip] at hi
  exact ⟨hi,Peak.above_root H hu.left.scale hj hm' b⟩

include f g in
theorem axis_exact : ∀ᶠ x in 𝓝 (basePt 1 0,a), Peak.inward x →
    ((Center.axis c x).1.actual c).f (height c J (Center.axis c x)) = 0 ∧
    ∀ d, ((Center.axis c x).1.actual c).D d =ᶠ[𝓝 (height c J (Center.axis c x))] fun _ => 0 := by
  have ht := (Center.axis_c c a 1 0).tendsto
  rw [axis0] at ht
  have hh := ((actual_c (r := 1) c).continuous.tendsto (atLimit a 1))
  rw [actual_limit] at hh
  filter_upwards [ht.eventually (open_near f g 4),axis_phase f.station.exit.scale a 1 0,
    axis_pass f g,ht.fst_nhds.eventually (hh.eventually center_near)] with x hx he hp hc hm
  have ho := hx hm.1 hm.2
  have hv := hc (he hm.1) rfl _ ho.1.le (ho.2.mp (hp hm))
  exact ⟨sub_eq_zero.mpr hv.self_of_nhds,test_zero hv⟩

end CrossZero.UpperArc.Pole
