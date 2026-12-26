module

public import CrossZero.AfterState

@[expose] public section

/-! The smoothly extended cut equals the original field point at
a positive radial parameter. The input trajectory is never
continued through a point of vanishing projected speed. -/
noncomputable section
open Set Filter Topology Real
open scoped ContDiff
namespace CrossZero.UpperArc.Double.After
open Horizontal Fiber Equator Pole
open Saddle hiding ref tip
variable {a c l t s u v r e U V κ : ℝ} {p : Settings} {x : Family} {z : Plane}
  {K : Set BasePoint} {b : Chart K (8+1)} {g : Sector c κ}
variable {y : Trial}
namespace Cut
variable (h : Box g a e) (k : Cut b c a e r v)

lemma physical (hT : 0 < T a y.1.2) (hn : 0 < den g a y) :
    let z := xy (T a y.1.2) (finish g a y)
    z.1 < 0 ∧ UpperArc.ratio z = rel g a y ∧ encode c y.1.1 z = state g a y := by
  let z := xy (T a y.1.2) (finish g a y)
  have hz : z.1 = -den g a y/T a y.1.2 := by
    simp only [z,xy,cart,base,den]
    field_simp
  have hr : UpperArc.ratio z = rel g a y := by
    rw [UpperArc.ratio,hz,rel]
    field_simp
  refine ⟨hz.trans_lt (div_neg_of_neg_of_pos (neg_neg_of_pos hn) hT),hr,?_⟩
  change encode c y.1.1 z = _
  rw [encode,verticalScale,hr,state]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  change (finish g a y).2/T a y.1.2*(T a y.1.2/den g a y)*(1+rel g a y) = _
  rw [← mul_div_assoc,div_mul_cancel₀ _ hT.ne']

lemma decode (b : Chart K (8+1)) (hc : 0 < c) (hm : 0 < y.1.1.m)
    (hT : 0 < T a y.1.2) (hn : 0 < den g a y) (hv : b.Valid (state g a y)) :
    b.read c y.1.1 (y.1.1.m*(y.1.2*gain g b a y)) (level g b a y) =
      Equator.read c (data a y.1) (finish g a y) := by
  obtain ⟨hz,hr,he⟩ := physical hT hn
  rw [← he] at hv
  have hi := Section.read b hc hm hz hv
  rw [Section.label,Section.normal,hr,he] at hi
  have hh : y.1.2*gain g b a y = rel g a y * exp (b.theta (state g a y)) := by
    rw [gain,← mul_assoc,← mul_div_assoc];rfl
  rw [hh]
  exact hi

include h k

lemma advance (hc : 0 < c) :
    ∀ᶠ y : Trial in 𝓝 ((baseP,e),r), 0 < y.1.1.m → 0 < y.1.2 →
      Above (y.1.1.actual c).field (g.read y.1.1 (T a y.1.2) (1+a))
        (b.read c y.1.1 (y.1.1.m*(y.1.2*gain g b a y)) (level g b a y)) := by
  have ht := (state_c h k.bounds).continuousAt.tendsto
  rw [state_ref h k.bounds] at ht
  have hn := (den_ref h k.bounds).trans_gt (A_pos h.pos (k.bounds.2.trans (end_lt h.pos)))
  filter_upwards [flight h k.bounds hc,ht.eventually k.good,
    (den_c h k.bounds).continuousAt.eventually (lt_mem_nhds hn),
    continuousAt_fst.snd.eventually (gt_mem_nhds h.below)] with y hi hv hn hh hm hp
  rw [decode b hc hm (T_pos h.pos ⟨hp,hh⟩) hn hv]
  exact hi hm hp

lemma level_c : ContDiffAt ℝ 10 (level g b a) ((baseP,e),r) := by
  have hh := k.good.self_of_nhds.regular
  rw [← state_ref h k.bounds] at hh
  exact (hh.comp _ (f := state g a) ((state_c h k.bounds).of_le (by norm_num))).snd.snd

lemma transverse : ∃ d > 0, HasDerivAt (fun t => level g b a ((baseP,e),t)) d r := by
  obtain ⟨d,hd,he⟩ := k.slope
  refine ⟨d,hd,he.congr_of_eventuallyEq ?_⟩
  filter_upwards [Ioo_mem_nhds k.bounds.1 k.bounds.2] with t ht
  exact level_ref h ht b

end Cut
end CrossZero.UpperArc.Double.After
