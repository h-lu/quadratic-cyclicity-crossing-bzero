module

public import CrossZero.EquatorIdeal

@[expose] public section

/-! Recover the mixed coefficient on the boundary, including its
value on either of the two axes by density. -/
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
open Defect Fiber
variable (f g)

lemma perturb (r : ℝ) : ∀ᶠ u in 𝓝[>] (0:ℝ), r+u ≠ 0 := by
  by_cases hr : r = 0
  · subst r
    filter_upwards [self_mem_nhdsWithin] with u hu
    simpa using (show (0:ℝ) < u from hu).ne'
  · have hh : ContinuousAt (fun u => r+u) 0 := by fun_prop
    exact (hh.eventually_ne (by simpa using hr)).filter_mono nhdsWithin_le_nhds

variable {V : Two Triple → ℝ}

lemma mixed_face (hV : ContDiffAt ℝ 4 V ((basePt 1 0,a),G))
    (he : ∀ᶠ x in 𝓝 ((basePt 1 0,a),G), x.1.1 ∈ Sector →
        core f g x = x.1.2*x.2*V x) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), V ((basePt 1 s,a),G) = -slopeS a 1 (1/s) := by
  have ht : Tendsto (fun s : ℝ => (a,s)) (𝓝[>] 0) (𝓝 (a,0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (continuousAt_const.prodMk continuousAt_id)
  have hp : Tendsto (fun s : ℝ => ((basePt 1 s,a),G)) (𝓝[>] 0) (𝓝 ((basePt 1 0,a),G)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (show ContinuousAt (fun s : ℝ => ((basePt 1 s,a),G)) 0 by unfold basePt;fun_prop)
  filter_upwards [ht.eventually (eventually_eventually_nhds.mpr (central_face f g)),
    hp.eventually (eventually_eventually_nhds.mpr he),hp.eventually (hV.eventually (by simp)),
    self_mem_nhdsWithin] with s hf hx hv hs
  have h₁ : Tendsto (fun t : ℝ => (a+t,s)) (𝓝[>] 0) (𝓝 (a,s)) := by
    have hu : ContinuousAt (fun t : ℝ => (a+t,s)) 0 := by fun_prop
    simpa using (hu.continuousWithinAt (s := Ioi 0)).tendsto
  have h₂ : Tendsto (fun t : ℝ => ((basePt 1 s,a+t),G+t)) (𝓝[>] 0)
      (𝓝 ((basePt 1 s,a),G)) := by
    have hu : ContinuousAt (fun t : ℝ => ((basePt 1 s,a+t),G+t)) 0 := by fun_prop
    simpa using (hu.continuousWithinAt (s := Ioi 0)).tendsto
  have h₃ : Tendsto (fun t : ℝ => ((a+t,(1:ℝ)),1/s)) (𝓝[>] 0) (𝓝 ((a,1),1/s)) :=
    by
      have hu : ContinuousAt (fun t : ℝ => ((a+t,(1:ℝ)),1/s)) 0 := by fun_prop
      simpa using (hu.continuousWithinAt (s := Ioi 0)).tendsto
  apply tendsto_nhds_unique_of_eventuallyEq (hv.continuousAt.tendsto.comp h₂)
    ((((regular hs).slopeS_c a).tendsto.comp h₃).neg)
  filter_upwards [h₁.eventually hf,h₂.eventually hx,perturb a,perturb G] with t ht hu ha hg
  have hr := hu ⟨hs,Or.inr rfl⟩
  change central f g (origin (a+t) 1 s (G+t) 0,0) = (a+t)*(G+t)*_ at hr
  rw [ht hs,neg_zero,zero_sub] at hr
  apply mul_left_cancel₀ (mul_ne_zero ha hg)
  dsimp only [Function.comp_apply]
  rw [← hr,mul_neg]

lemma expand (A : ℝ) (he : ∀ᶠ x in 𝓝 ((basePt 1 0,a),G), x.1.1 ∈ Sector →
        core f g x = x.1.2*x.2*V x) :
    ∀ᶠ x in 𝓝 (origin a 1 0 G A,(0:ℝ)), x.1.1.1.1 ∈ Sector →
      central f g x = x.1.2*linear f g x.1+coef x.1*V x.1.1+x.2*drift f g x := by
  filter_upwards [continuousAt_fst.fst.eventually he] with x hx hm
  rw [drift,linear,divide_mul,divide_mul,coef,← hx hm]
  unfold core slice
  ring

end CrossZero.UpperArc.Equator
