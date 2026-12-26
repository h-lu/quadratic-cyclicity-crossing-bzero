module

public import CrossZero.CornerNumerator

@[expose] public section

/-! Exact positive, differentiable multiplier relating the
cross-multiplied comparison and the derivative in the true height. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Corner
open Horizontal Fiber Saddle
variable {c s t u v a w κ y : ℝ} {p : Settings} {x : Family} {z : Zoom}

variable {K : Set BasePoint} {N : ℕ} {b : Chart K (8+1)}
  {W : Weight b (N+1)} {M : ℝ}
open Peak (atTime)

namespace Pair
variable (h : Pair W c v)

lemma zoom_t (hd : p.δ = 0) (hk : p.k = 0) (ha : p.a = 1) :
    Tendsto zoom (𝓝 ((0:ℝ),p,(0:ℝ))) (𝓝 tip) := by
  rw [← show zoom (0,p,0) = tip from face hd hk ha]
  exact (zoom_c (s := 1)).continuous.tendsto _

lemma key (hd : p.δ = 0) (hk : p.k = 0) (ha : p.a = 1) :
    ∀ᶠ z in 𝓝 ((0:ℝ),p,(0:ℝ)), h.valid z →
      deriv ((UpperArc.field c z).D 1) (h.Q (zoom z)) = h.action z z.2.2*h.num z ∧
      deriv (h.level z) z.2.2 < 0 ∧ 0 < h.m (zoom z) ∧ 0 < h.pl z ∧ 0 < h.pr z := by
  have ht := zoom_t hd hk ha
  filter_upwards [ht.eventually h.nearby,ht.eventually h.l_motion,ht.eventually h.r_motion]
    with z hu hl hr hz
  let x := zoom z
  have hw := hz.1.2
  have hv := hu hw
  have h₀ : ContinuousAt (fun t : ℝ => (x.1,t)) x.2 := by fun_prop
  have hg := (hv.self_of_nhds).gates
  have hh : 0 < scaleD c z := pow_pos (mul_pos h.scale hz.1.1) _
  obtain ⟨h₁,h₂⟩ := h.caps hz.1 hg
  have ho := hz.2
  rw [← actual_zoom] at ho ⊢
  obtain ⟨k,hk,hk'⟩ := hv.self_of_nhds.height
  have he := Moving.gradient_identity (p := x.1) (q := h.level z) (m := fun t => h.m (x.1,t))
    (y := fun t => h.L (x.1,t)) (z := fun t => h.R (x.1,t))
    (u := fun t => h.lrate (x.1,t)) (j := fun t => h.rrate (x.1,t))
    (α := h.dl x) (β := h.dr x) (h₀.eventually hv) ho hh (hl hw.2).2 (hr hw.2).2
  rw [Params.D_deriv_factor] at he
  refine ⟨?_,hk'.deriv.trans_lt hk,hv.self_of_nhds.left.clock,
    h₁.trans_gt (hg.left.cap_pos hh (pass_iff.mp ho.passes).1),
    h₂.trans_gt (hg.right.cap_pos hh (pass_iff.mp ho.passes).2)⟩
  rw [action,num,show atTime z z.2.2 = z from rfl,h₁,h₂,div_mul_eq_mul_div,
    eq_div_iff hh.ne',mul_comm _ (scaleD c z)]
  exact he

lemma level_c : ∀ᶠ x in 𝓝 tip, h.live x →
    ContDiffAt ℝ 2 (fun t => h.Q (x.1,t)) x.2 := by
  filter_upwards [h.feasible,continuousAt_fst.eventually h.ready] with x hh he hm
  exact he.level_c (hh hm.2)

lemma track (hd : p.δ = 0) (hk : p.k = 0) (ha : p.a = 1) :
    ∀ᶠ z in 𝓝 ((0:ℝ),p,(0:ℝ)), h.valid z →
      Tracks ((UpperArc.field c z).D 1) (h.level z) (fun t => h.num (atTime z t)) z.2.2 := by
  have ht := zoom_t hd hk ha
  filter_upwards [eventually_eventually_nhds.mpr (h.key hd hk ha),ht.eventually h.level_c,
    ht.eventually h.live_near,(h.pl_c hd hk ha).eventually (by simp),
    (h.pr_c hd hk ha).eventually (by simp),ht.eventually (h.m_c.eventually (by simp))]
    with z hh hq hv hl hr hm hz
  have hw := hz.1.2
  have hd : 0 < scaleD c z := pow_pos (mul_pos h.scale hz.1.1) _
  have hc : ContDiffAt ℝ 2 (h.level z) z.2.2 := hq hw
  obtain ⟨_,ha,hb,hu,hj⟩ := hh.self_of_nhds hz
  have he := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos ha hb) hu) hj
  have hi : DifferentiableAt ℝ (atTime z) z.2.2 := by unfold atTime;fun_prop
  refine ⟨h.action z,div_pos (div_pos_of_neg_of_neg (by norm_num) he) hd,?_,?_⟩
  · have H := (hm.differentiableAt (by norm_num)).comp z.2.2
      (f := fun t => ((zoom z).1,t)) (by fun_prop)
    have L := (hl.differentiableAt (by norm_num)).comp z.2.2 (f := atTime z) hi
    have R := (hr.differentiableAt (by norm_num)).comp z.2.2 (f := atTime z) hi
    exact ((differentiableAt_const (c := (-1:ℝ)) (x := z.2.2)).div ((((deriv_diff hc).mul H).mul L).mul R) he.ne).div_const (scaleD c z)
  have ht' : ContinuousAt (fun t => ((zoom z).1,t)) z.2.2 := by fun_prop
  filter_upwards [hi.continuousAt.eventually hh,ht'.eventually (hv hw),
    hc.continuousAt.eventually hz.2.eventually] with t ht hy ho
  exact (ht ⟨⟨hz.1.1,hy⟩,ho⟩).1

end Pair
end CrossZero.UpperArc.Corner
