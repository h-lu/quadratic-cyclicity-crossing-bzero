module

public import CrossZero.TriangleAxis
public import CrossZero.PeakOpen

@[expose] public section

/-! At the invariant triangle, openness holds on the entire
punctured side of the moving saddle. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Peak
open Horizontal Saddle
variable {a c v : ℝ} {K : Set BasePoint} {J N : ℕ}
  {b : Chart K (8+1)} {w : Weight b (N+1)} {x : Family}

open Center
variable {p : Settings} {β τ l y : ℝ}

lemma above_root (h : Triangle c p τ β l) (hc : 0 < c) (hl : l < y) (hp : 0 < 2*l-β)
    (b : Chart K (8+1)) : allowed b c p (p.m*y) 1 := by
  intro u hu
  have hm := h.scale
  have hv := (mul_lt_mul_of_pos_left hl hm).trans_le hu.1
  have hu' : 0 < u := (mul_pos hm h.sign).trans hv
  have he := pi_factor b.A c (ray_physical p u) (add_pos hm hu').ne'
  change b.pi (c,Horizontal.ray p u) =
    c^2*(u^2-p.b*u+p.g+c*p.δ*u^2*(p.m+u)*piFactor b.A (c,Horizontal.ray p u)) at he
  have ht : b.pi (c,Horizontal.ray p u) = c^2*((u-p.m*l)*(u+p.m*l-p.m*β)) := by
    rw [he,h.drift,h.low,h.poly]
    ring
  rw [Chart.heightSpeed,ht]
  exact mul_pos hu' (mul_pos (pow_pos hc _) (mul_pos (sub_pos.mpr hv)
    (by linarith [mul_pos hm hp])))

lemma margin (a : ℝ) : 0 < 2*pos (-a)+a := by linarith [gap_eq a,pos_pos a,pos_pos (-a)]

def inward (x : Slice) := x.1 ∈ cone ∧ 0 < x.1.2

namespace Shot
variable (f : Shot w c v a J)

lemma star_axis : ∀ᶠ x in 𝓝 (basePt (-1) 0,a), x.1 ∈ cone →
    f.f.star (axis c x).1 = larger c x ∧
    Triangle.On c (info c x).1 (info c x).2 ∧
    0 < 2*larger c x-Center.β c x := by
  have ht := info_t c 0 (Peak.ray a) (margin a)
  have hg : ContinuousAt (fun y : Triangle.Info => 2*y.2.2.2-y.2.2.1) (baseInfo a) := by fun_prop
  have hh : 0 < 2*pos (-a)- -a := by rw [sub_neg_eq_add];exact margin a
  filter_upwards [ht.eventually f.f.aligned,triangle_axis c 0 (Peak.ray a) (margin a),
    ht.eventually (hg.eventually (lt_mem_nhds hh))] with x hx hi hp hm
  exact ⟨hx (hi hm),hi hm,hp⟩

lemma live_axis : ∀ᶠ x in 𝓝 (basePt (-1) 0,a), inward x → f.Live (axis c x) := by
  have ht := (axis_c c a (-1) 0).tendsto
  rw [axis0] at ht
  filter_upwards [f.star_axis,ht.eventually f.nearby,
    ht.eventually (f.f.smooth.continuousAt.eventually (lt_mem_nhds f.f.positive))]
    with x hh hx hp hm
  obtain ⟨he,h,hq⟩ := hh hm.1
  have hs := hx hm.1 hm.2
  have hl : larger c x < f.L (axis c x) := by
    rw [L,he]
    exact lt_add_of_pos_right _ (mul_pos (f.weight_pos hm.2) hp)
  exact ⟨hs.self_of_nhds.domain.mpr (above_root h f.exit.scale hl hq b),hs⟩

end Shot

lemma axis_both (f : Shot w c v a J) (g : Shot w c v (-a) J) :
    ∀ᶠ x in 𝓝 (basePt (-1) 0,a), inward x → Both f g (axis c x) := by
  have ht := (axis_c c a (-1) 0).tendsto
  rw [axis0] at ht
  have hs : ContinuousAt (fun x : Slice => (x.1,-x.2)) (basePt (-1) 0,a) := by fun_prop
  filter_upwards [f.live_axis,hs.eventually g.live_axis,
    ht.eventually (eventually_eventually_nhds.mpr (physical_eq f g))] with x hx hy he hm
  exact ⟨hx hm,by rw [axis_swap];exact hy hm,he⟩

lemma axis_exact (f : Shot w c v a J) (g : Shot w c v (-a) J) :
    ∀ᶠ x in 𝓝 (basePt (-1) 0,a), inward x →
      ((axis c x).1.actual c).f (f.top (axis c x)) = 0 ∧
        ∀ d, ((axis c x).1.actual c).D d =ᶠ[𝓝 (f.top (axis c x))] fun _ => 0 := by
  have ht := (axis_c c a (-1) 0).tendsto
  rw [axis0] at ht
  filter_upwards [ht.eventually (exact_center f g),axis_phase f.exit.scale a (-1) 0,
    axis_both f g] with x hx he hb hm
  exact hx hm.1 hm.2 (he hm.1) rfl (hb hm).passes'

end CrossZero.UpperArc.Peak
