module

public import CrossZero.CornerOpposite
public import CrossZero.PeakAxis

@[expose] public section

/-! Exact entry roots on the centre locus, evaluated at the
physical moving boundary even as its sign changes. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Corner
open Horizontal Fiber Saddle
variable {c s t u v a w κ y : ℝ} {p : Settings} {x : Family} {z : Plane}

variable {K : Set BasePoint} {N : ℕ} {b : Chart K (8+1)}
  {W : Weight b (N+1)} {M : ℝ}
open Center
variable {l τ β : ℝ} {i : Triangle.Info} {s₀ : Slice}

abbrev mid : Slice := (basePt 0 0,1)
def mirrorInfo (c : ℝ) (x : Slice) := info c (x.1,-x.2)
lemma to_axis (c : ℝ) : Tendsto (axis c) (𝓝 mid) (𝓝 tip) := by
  simpa only [axis0] using (axis_c c 1 0 0).tendsto
lemma to_start (c : ℝ) : Tendsto (mirrorInfo c) (𝓝 mid) (𝓝 start) := by
  have hr : Ray (-1) 0 1 := ⟨one_pos,by norm_num [cubic]⟩
  have ht : ContinuousAt (fun x : Slice => (x.1,-x.2)) mid := by fun_prop
  exact (info_t c 0 hr (by norm_num)).comp ht.tendsto

lemma mirror_fst (c : ℝ) (x : Slice) : (mirrorInfo c x).1 = (axis c x).1.flip :=
  congrArg Prod.fst (axis_swap c x).symm

lemma mirror_on (c : ℝ) : ∀ᶠ x in 𝓝 mid, x.1 ∈ cone →
    Triangle.On c (mirrorInfo c x).1 (mirrorInfo c x).2 := by
  have hr : Ray (-1) 0 1 := ⟨one_pos,by norm_num [cubic]⟩
  have ht : ContinuousAt (fun x : Slice => (x.1,-x.2)) mid := by fun_prop
  exact ht.eventually (triangle_axis c 0 hr (by norm_num))

namespace Pair
variable (h : Pair W c v)

structure Mark (p : Settings) (τ β l : ℝ) : Prop where
  line : Triangle c p.flip τ β l
  gap : 0 < 2*l-β
  loc : h.e.τ p = -τ
  sign : 0 < l-β ↔ τ < 0
  left : h.L (p,h.e.edge p) = max 0 (l-β)
  right : h.g.R (p,0) = l

lemma on_line : ∀ᶠ x in 𝓝 start, Triangle.On c x.1 x.2 →
    h.Mark x.1.flip x.2.1 x.2.2.1 x.2.2.2 := by
  have hg : ContinuousAt (fun x : Triangle.Info => 2*x.2.2.2-x.2.2.1) start := by fun_prop
  have hp : 0 < 2*start.2.2.2-start.2.2.1 := by norm_num [start,Triangle.start]
  filter_upwards [opposite_t.eventually (h.f.identity h.align),h.g.aligned,
    h.e.location,hg.eventually (lt_mem_nhds hp)] with x hl hr hh hg ho
  obtain ⟨ha,hb⟩ := hh ho
  have hs := second ho hb
  refine ⟨by rw [Settings.flip_flip];exact ho,hg,ha,hs,?_,hr ho⟩
  rw [End.edge,ha]
  by_cases ht : x.2.1 < 0
  · rw [max_eq_right (neg_pos.mpr ht).le,max_eq_right (hs.mpr ht).le]
    exact hl (companion ho (hs.mpr ht)) ht
  rw [max_eq_left (neg_nonpos.mpr (le_of_not_gt ht)),h.L0,
    max_eq_left (le_of_not_gt (mt hs.mp ht))]

lemma marks : ∀ᶠ x in 𝓝 mid, x.1 ∈ cone →
    ∃ τ β l, h.Mark (axis c x).1 τ β l := by
  filter_upwards [(to_start c).eventually h.on_line,mirror_on c] with x hx ho hm
  have hv := hx (ho hm)
  rw [mirror_fst,Settings.flip_flip] at hv
  exact ⟨_,_,_,hv⟩

lemma Mark.left_root {h : Pair W c v} (hm : h.Mark p τ β l) (ht : 0 < h.e.τ p) :
    Triangle c p τ (-β) (h.L (p,h.e.τ p)) := by
  have hi : 0 < l-β := hm.sign.mpr (neg_pos.mp (hm.loc ▸ ht))
  have he := hm.left
  rw [End.edge,max_eq_right ht.le,max_eq_right hi.le] at he
  rw [he]
  have hj := companion hm.line hi
  rwa [Settings.flip_flip] at hj

lemma admitted : ∀ᶠ x in 𝓝 mid, h.live (axis c x) →
    ((axis c x).1.actual c).passes (h.Q (axis c x)) := by
  filter_upwards [h.marks,(to_axis c).eventually h.margins,(to_axis c).eventually h.gates]
    with x hi hj hg hx
  obtain ⟨τ,β,l,hm⟩ := hi hx.1
  obtain ⟨hl,hr⟩ := hj hx
  rw [hm.left] at hl
  rw [hm.right] at hr
  have hv := (hg hx).1
  apply hv.domain.mpr
  have hd := reflected_allowed hm.line h.scale hv.left.sign ((le_max_right ..).trans_lt hl) b
  rw [Settings.flip_flip] at hd
  exact ⟨hd,Peak.above_root hm.line h.scale hr hm.gap b⟩

end Pair
end CrossZero.UpperArc.Corner
