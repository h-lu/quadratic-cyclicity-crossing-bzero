module

public import CrossZero.CornerQuotient

@[expose] public section

/-! Transfer to the derivative of the same physical return,
including the slope at a double contact. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Corner
open Horizontal Fiber Saddle
variable {c s t u v a w κ y : ℝ} {p : Settings} {x : Family} {z : Zoom}

variable {K : Set BasePoint} {N : ℕ} {b : Chart K (8+1)}
  {W : Weight b (N+1)} {M : ℝ}
open Peak (atTime)

open Center
open Peak (onAxis zoom_onAxis adjustTime)
open Pole (lin quad rest split_axes axisSlice)
namespace Pair
variable (h : Pair W c v) {G₀ A₀ : ℝ} {y : Data}
variable {q : Signal} {R : Signal → ℝ} {n : ℕ}

def Signs (q : Signal) :=
  (q.2.1.1.2 ≤ 0 → 0 < h.T q) ∧
  (0 ≤ q.2.1.1.2 → h.R₀ q.2 ≤ 0 → 0 < h.F₁ q) ∧
  (q.2.1.1.2 ≤ 0 → 0 ≤ h.R₀ q.2 → h.F₁ q < 0)

include h in
lemma phase (G A : ℝ) : ∀ᶠ q in 𝓝 (ref G A), 0 < (viewZ c q).1 →
    ∃ u > 0, (UpperArc.field c (viewZ c q)).signedPhase = u*q.2.1.1.2 := by
  have ht : Tendsto (fun q : Signal => q.2.1.1.1.1) (𝓝 (ref G A)) (𝓝 (basePt 0 0)) :=
    continuousAt_snd.fst.fst.fst.fst.tendsto
  have ha : Tendsto (fun q : Signal => q.2.1.1.1.2) (𝓝 (ref G A)) (𝓝 1) :=
    continuousAt_snd.fst.fst.fst.snd.tendsto
  filter_upwards [ht.eventually (ok c 0 0),ha.eventually (lt_mem_nhds one_pos)] with q hj ha hp
  have hs : 0 < Center.scale c q.2 := mul_pos h.scale hp
  refine ⟨_,mul_pos (pow_pos hs 3) ha,?_⟩
  rw [viewZ,chartZ_signed hj,coef,mul_assoc]

lemma compare_test (G A : ℝ) : ∀ᶠ q in 𝓝 (ref G A), h.Solves q.2 q.1 → h.valid (viewZ c q) →
    h.Signs q → Test ((UpperArc.field c (viewZ c q)).D 1) (h.level (viewZ c q))
      (along h.F₁ q) (along h.T q) (h.R₀ q.2)
      (UpperArc.field c (viewZ c q)).signedPhase (time q) := by
  have ht := view_t c G A
  have hz := viewZ_t c G A
  filter_upwards [h.phase G A,h.rises G A,h.F₁_d G A,eventually_eventually_nhds.mpr
    (h.F₁_eq G A),ht.eventually h.level_c,ht.eventually h.live_near,
    hz.eventually (h.track (p := Center.profile 1 0 G A) rfl rfl rfl)]
    with q hb hu hd he hl hv hh hs hx hj
  obtain ⟨hk,hk',k,hp,hk''⟩ := hd hx.1
  obtain ⟨a,ha,ha'⟩ := hb hx.1.1
  rw [ha']
  refine ⟨?_,hu.2.2,⟨k,hp,hk''⟩,fun h => hj.1 (le_of_not_gt fun hb => h.not_gt (mul_pos ha hb)),
    fun h => hj.2.1 ((mul_nonneg_iff_of_pos_left ha).mp h),
    fun h => hj.2.2 (le_of_not_gt fun hb => h.not_gt (mul_pos ha hb))⟩
  apply h.derivative_unit hx (hl hx.1.2) hk''.differentiableAt
  apply (hh hx).transfer hk' hk
  have ht' : Tendsto (run q) (𝓝 (time q)) (𝓝 q) := (run_q (n := 1) q).continuous.tendsto _
  have hc : ContinuousAt (fun t => ((zoom (viewZ c q)).1,t)) (time q) := by fun_prop
  filter_upwards [ht'.eventually he,hc.eventually (hv hx.1.2)] with u hi hh
  exact hi (hs.time u) ⟨hx.1.1,hh⟩

end Pair
end CrossZero.UpperArc.Corner
