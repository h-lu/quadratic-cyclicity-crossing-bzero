module

public import CrossZero.ProjectionThreshold

@[expose] public section

/-! At and above the exact threshold the comparisons start on
the monotone side, even for sequences tangent to the threshold. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Corner
open Horizontal Fiber Saddle
variable {c s t u v a w κ y : ℝ} {p : Settings} {x : Family} {z : Zoom}
variable {K : Set BasePoint} {N : ℕ} {b : Chart K (8+1)}
  {W : Weight b (N+1)} {M : ℝ}
open Peak (atTime)

variable {ι : Type*} {F : Filter ι} {P : ι → Params} {Z : ι → Zoom} {X : ι → ℝ}

lemma phase_threshold : ∀ᶠ p in 𝓝 (0:Params), 0 < p.α → p.n < 3 → 0 < p.signedPhase →
    kInf p.B p.α ≤ p.k := by
  have ht : Tendsto (fun p : Params => p.k) (𝓝 0) (𝓝 0) := continuousAt_snd.fst.tendsto
  have hh : ∀ᶠ x in 𝓝 (0:ℝ), 0 < 1+4*x :=
    (show ContinuousAt (fun x : ℝ => 1+4*x) 0 by fun_prop).eventually
      (lt_mem_nhds (by norm_num))
  filter_upwards [ht.eventually hh,ht.eventually Mixed.gain_positive] with p hi hg ha hn hp
  have hB : Bstar p.k < p.B := sub_pos.mp (pos_of_mul_pos_right hp ha.le)
  have hk : 0 ≤ p.k := not_lt.mp fun hk => ha.ne' (Projection.flat hn hk hB)
  have h₀ : 0 < p.B :=
    lt_of_le_of_lt (nonneg_of_mul_nonneg_left ((Mixed.star_mul hi).trans_ge hk) hg) hB
  by_contra! hk'
  rw [Params.n,bound,ite_eq_right (fun h => h.2.1.not_ge hk),
    ite_eq_left ⟨ha.ne',h₀,hk,hk'⟩] at hn
  exact hn.false

namespace Pair
variable (h : Pair W c v)

lemma physical_start (s : Escape F P (fun i => (P i).α) X 1 0)
    (hz : Peak.Represents F P (fun i => (P i).α) c Z)
    (hn : ∀ᶠ i in F, (P i).n < 3) :
    ∀ᶠ i in F, h.η (atTime (Z i) 0) = 0 ∧
      (0 < (P i).signedPhase → 0 ≤ h.G (atTime (Z i) 0)) := by
  filter_upwards [(s.chart c).eventually h.initial_zoom,hz,hz.laws h.scale s.pos,
    s.pos,s.field.eventually phase_threshold,hn] with i hi he hh hp ha hm
  obtain ⟨h₁,h₂⟩ := hi _ he.2 (div_self hp.ne') (div_pos hp h.scale)
  rw [hh.2.2.1] at h₂
  exact ⟨h₁,fun hb => not_lt.mp fun ht => (ha hp hm hb).not_gt (h₂.mp ht)⟩

lemma strict_T (G A : ℝ) : ∀ᶠ x in 𝓝 (ref G A,(0:ℝ)), 0 < x.2 →
    along h.T x.1 0 < along h.T x.1 x.2 := by
  have ht : Tendsto (fun x : Signal × ℝ => run x.1 x.2) (𝓝 (ref G A,(0:ℝ))) (𝓝 (ref G A)) :=
    (run_c (n := 1)).continuous.tendsto _
  have hd : ∀ᶠ x in 𝓝 (ref G A,(0:ℝ)), 0 < deriv (along h.T x.1) x.2 :=
    (ht.eventually (h.rises G A)).mono fun _ hi => hi.2.2
  filter_upwards [near_radial hd] with x hi hp
  have hm : StrictMonoOn (along h.T x.1) (Icc 0 x.2) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t ht => (differentiableAt_of_deriv_ne_zero (hi t ht).ne').continuousAt.continuousWithinAt)
      fun t ht => hi t (interior_subset ht)
  exact hm (left_mem_Icc.mpr hp.le) (right_mem_Icc.mpr hp.le) hp

lemma outer_decreases (hd : p.δ = 0) (hk : p.k = 0) (ha : p.a = 1)
    (hm : p.m = 0) (hg : p.g = 1) :
    ∀ᶠ x in 𝓝 (((0:ℝ),p,(0:ℝ)),(0:ℝ)), 0 < x.2 →
      h.outerF (atTime x.1 x.2) < h.outerF (atTime x.1 0) := by
  obtain ⟨hf,he⟩ := h.outer_c hd hk ha hm hg
  let f (x : Base × ℝ) := h.outerF (x.1.1,x.1.2,x.2)
  have hc : ContDiffAt ℝ 7 f (((0:ℝ),p),0) :=
    hf.comp (((0:ℝ),p),(0:ℝ)) (f := fun x : Base × ℝ => (x.1.1,x.1.2,x.2))
      (contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.prodMk contDiffAt_snd))
  have ht : ContinuousAt (fun x : Zoom × ℝ => ((x.1.1,x.1.2.1),x.2))
      (((0:ℝ),p,(0:ℝ)),(0:ℝ)) := by fun_prop
  have hi := ht.eventually ((lastD_smooth (n := 6) hc).continuousAt.eventually
    (gt_mem_nhds (he.trans_lt (neg_neg_of_pos one_pos))))
  filter_upwards [near_radial hi] with x hj hp
  have hh (t) (ht : t ∈ Icc 0 x.2) : deriv (fun t => h.outerF (atTime x.1 t)) t < 0 := hj t ht
  have hu : StrictAntiOn (fun t => h.outerF (atTime x.1 t)) (Icc 0 x.2) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun t ht => (differentiableAt_of_deriv_ne_zero (hh t ht).ne).continuousAt.continuousWithinAt)
      fun t ht => hh t (interior_subset ht)
  exact hu (left_mem_Icc.mpr hp.le) (right_mem_Icc.mpr hp.le) hp

end Pair
end CrossZero.UpperArc.Corner
