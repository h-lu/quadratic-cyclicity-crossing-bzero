module

public import CrossZero.DoubleRoots

@[expose] public section

/-! On the central locus a first loss of return would force a
continuous intermediate value strictly between zero and the
positive returning left tail. This avoids any division by a
separating-root gap. -/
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
open Center
namespace Patch
variable (h : Patch d b v e) (f) {y : Slice}

def vary (y : Slice) (t : ℝ) : Slice := ((y.1.1,t),y.2)

lemma propagate {L R : ℝ → ℝ} (hl : l ≤ r)
    (hc : ContinuousOn L (Icc l r)) (hd : ContinuousOn R (Icc l r))
    (hp : ∀ x ∈ Icc l r, 0 < L x ∧ (0 < R x → L x = R x))
    (hr : 0 < R r) : 0 < R l := by
  by_contra! hn
  have hh := hp r (right_mem_Icc.mpr hl)
  have he := hp l (left_mem_Icc.mpr hl)
  obtain ⟨x,hx,h⟩ := intermediate_value_Icc hl ((continuousOn_const.mul hd).sub hc)
    (show (0:ℝ) ∈ Icc (2*R l-L l) (2*R r-L r) from
      ⟨by linarith [he.1],by linarith [hh.2 hr]⟩)
  change 2*R x-L x = 0 at h
  have hx' := hp x hx
  have hu : 0 < R x := by linarith [hx'.1]
  linarith [hx'.2 hu]

lemma vary_box {P : Slice → Prop} (hp : ∀ᶠ y in 𝓝 (centerPt 0), P y) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ᶠ y in 𝓝 (centerPt 0), y.1.2 ≤ r ∧
      ∀ t ∈ Icc y.1.2 r, P (vary y t) := by
  obtain ⟨δ,hd,he⟩ := Metric.eventually_nhds_iff.mp hp
  filter_upwards [Ioo_mem_nhdsGT hd] with r hr
  filter_upwards [continuousAt_fst.snd.eventually (gt_mem_nhds hr.1),
    Metric.ball_mem_nhds (centerPt 0) hd] with y hy hz
  refine ⟨hy.le,fun t ht => he ?_⟩
  change dist y (centerPt 0) < δ at hz
  simp only [Prod.dist_eq,max_lt_iff,vary,centerPt,basePt] at hz ⊢
  refine ⟨⟨hz.1.1,?_⟩,hz.2⟩
  rw [Real.dist_eq,_root_.sub_zero,abs_lt]
  have hh := hz.1.2
  rw [Real.dist_eq,_root_.sub_zero,abs_lt] at hh
  exact ⟨hh.1.trans_le ht.1,ht.2.trans_lt hr.2⟩

lemma axis_vary (c : ℝ) (y : Slice) (t : ℝ) :
    Center.axis c (vary y t) = ((Center.axis c y).1,t) := rfl

lemma return_at (hr : Station w c v (-2) 1) :
    ∀ᶠ y in 𝓝 (centerPt e), h.live (Center.axis c y) →
      (0 < h.rightTail w (Center.axis c y) ↔
        ((Center.axis c y).1.actual c).passes (h.level (Center.axis c y))) ∧
      0 < h.leftTail f (Center.axis c y) ∧ (0 < h.rightTail w (Center.axis c y) →
        h.leftTail f (Center.axis c y) = h.rightTail w (Center.axis c y)) := by
  filter_upwards [(axis_to c e).eventually (h.gates f hr),h.unobstructed f hr,h.central f hr]
    with y hg hl he hy
  have hh := (hg hy).1.positive
  exact ⟨⟨fun h' => hh.mpr ⟨hl hy,h'⟩,fun hp => (hh.mp hp).2⟩,hl hy,
    fun h' => (he hy (hh.mpr ⟨hl hy,h'⟩)).1⟩

variable {h : Patch d b v 0}

include f in
lemma in_from (hr : Station w c v (-2) 1) (h₁ : ∀ᶠ r in 𝓝[>] (0:ℝ),
    1 < h.R (hub r) ∧ ContinuousAt h.R (hub r))
    (h₂ : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ᶠ y in 𝓝 (centerPt 0),
      h.live (Center.axis c y) → ∀ t ∈ Icc y.1.2 r, h.live (Center.axis c (vary y t))) :
    h.admission := by
  obtain ⟨hl,hh⟩ := h.tails_c f hr
  have ht := axis_to c 0
  obtain ⟨r,⟨hr₁,hr₂⟩,ht',hi⟩ := (h₁.and (h₂.and (vary_box
    (((ht.eventually (h.gates f hr)).and (h.return_at f hr)).and
    ((ht.eventually (hl.eventually (by simp))).and (ht.eventually (hh.eventually (by simp)))))))).exists
  have he : Tendsto (fun y => swap (Center.axis c (vary y r))) (𝓝 (centerPt 0))
      (𝓝 (hub r)) := by
    have hu : Tendsto (fun y => vary y r) (𝓝 (centerPt 0)) (𝓝 (centerPt r)) :=
      (show ContinuousAt (fun y => vary y r) (centerPt 0) by unfold vary;fun_prop)
    exact ((swap_to r).comp (axis_to c r)).comp hu
  have hb := (tendsto_id.prodMk_nhds (hr₂.tendsto.comp he)).eventually
    (clear_above (c := c) (e := 0) hr₁)
  filter_upwards [ht',hi,hb] with y hv hy hb hL
  let L (t : ℝ) := h.leftTail f (Center.axis c (vary y t))
  let R (t : ℝ) := h.rightTail w (Center.axis c (vary y t))
  have hc : Continuous (fun t => Center.axis c (vary y t)) := by
    simp only [axis_vary];fun_prop
  have hm (t) (ht : t ∈ Icc y.1.2 r) := (hy.2 t ht).1.2 (hv hL t ht)
  have hi := right_mem_Icc.mpr hy.1
  have hg := ((hy.2 r hi).1.1 (hv hL _ hi)).1.right
  obtain ⟨h₃,h₄⟩ := hb hL.1
  have hp : 0 < R r := hg.positive.mp (hg.domain.mpr
    (above b hg.scale hg.ratio hg.sign (by rw [Settings.flip_δ];exact neg_zero) h₃ h₄))
  have ht₀ := left_mem_Icc.mpr hy.1
  apply (hm _ ht₀).1.mp
  exact propagate (L := L) (R := R) hy.1
    (fun t ht => ((hy.2 t ht).2.1.continuousAt.comp (f := fun t => Center.axis c (vary y t))
      hc.continuousAt).continuousWithinAt)
    (fun t ht => ((hy.2 t ht).2.2.continuousAt.comp (f := fun t => Center.axis c (vary y t))
      hc.continuousAt).continuousWithinAt)
    (fun t ht => (hm t ht).2) hp

end Patch
end CrossZero.UpperArc.Double
