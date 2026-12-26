module

public import CrossZero.CornerTransport

@[expose] public section

/-! Positivity throughout the true branch. The scalar law holds
across both moving zeros, including their common zero. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Corner
open Horizontal Fiber Saddle
variable {c s t u v a w κ y : ℝ} {p : Settings} {x : Family} {z : Plane}

variable {r : Frame c}

namespace Graph.Kernel
variable {g : Graph c} (k : Kernel g)

lemma positive (hκ : 0 < κ) (ht : t ∈ Icc 0 κ)
    (hp : ∀ u ∈ Icc t (3*κ), 0 < g.speed (p,u))
    (hl : ∀ u ∈ Icc t (3*κ), g.speed (p,u)*lastD (k.E κ) (p,u) = k.E κ (p,u)-source (u/κ)) :
    0 < k.E κ (p,t) := by
  let F (x : ℝ) := 4*κ-x
  let B (x : ℝ) := k.E κ (p,F x)
  have h : 0 < B (F t) := by
    apply Double.positive_transport (G := fun x => g.speed (p,F x))
      (R := fun x => source (F x/κ)) hκ (by unfold F;linarith [ht.2])
    · exact fun x _ => g.speed_cont.continuousAt.comp (f := fun x => (p,F x))
        (x := x) (by unfold F;fun_prop)
    · simpa only [B,show F κ = 3*κ by unfold F;ring] using k.E_pos hκ p
    intro x hx
    have hh : F x ∈ Icc t (3*κ) := by
      unfold F at *
      exact ⟨by linarith [hx.2],by linarith [hx.1]⟩
    have hF : HasDerivAt F (-1) x := (hasDerivAt_id' x).const_sub _
    have hd := (lastD_eq (n := 15) (k.E_c κ).contDiffAt (x := (p,F x))).comp x hF
    refine ⟨hp _ hh,Real.smoothTransition.nonneg _,_,hd,?_⟩
    change g.speed (p,F x)*(lastD (k.E κ) (p,F x)*(-1)) = _ - k.E κ (p,F x)
    rw [← mul_assoc,hl _ hh]
    ring
  rwa [show B (F t) = k.E κ (p,t) by unfold B F;rw [sub_sub_cancel]] at h

end Graph.Kernel

structure Factor (e : End c) (g : Graph c) where
  E : Family → ℝ
  smooth : ContDiff ℝ 16 E
  law : ∀ᶠ x in 𝓝 tip, e.M g x*lastD E x = E x
  positive : ∀ᶠ x in 𝓝 tip, e.edge x.1 < x.2 → 0 < E x

theorem factor (e : End c) (g : Graph c) : Nonempty (Factor e g) := by
  obtain ⟨k⟩ := g.kernel
  obtain ⟨κ,hκ,hl,hh⟩ := (eventually_mem_nhdsWithin.and
    (k.laws.and (strip (g.rate (e := e))))).exists
  change 0 < κ at hκ
  have hp : Tendsto (Prod.fst : Family → Settings) (𝓝 tip) (𝓝 origin) := continuousAt_fst
  have hq : Tendsto (Prod.snd : Family → ℝ) (𝓝 tip) (𝓝 0) := continuousAt_snd
  have ht : ∀ᶠ x in 𝓝 tip, (∀ t ∈ Icc (-κ) (3*κ),
      g.speed (x.1,t)*lastD (k.E κ) (x.1,t) = k.E κ (x.1,t)-Graph.source (t/κ)) ∧
      (∀ t ∈ Icc (-κ) (3*κ), 1/2 < g.decay (x.1,t) ∧ g.speed (x.1,t) = e.M g (x.1,t) ∧
        (e.edge x.1 < t → 0 < g.speed (x.1,t))) ∧ x.2 ∈ Icc (-κ) κ :=
    (hp.eventually hl).and ((hp.eventually hh).and
      (hq.eventually (Icc_mem_nhds (neg_neg_of_pos hκ) hκ)))
  refine ⟨⟨k.E κ,k.E_c κ,?_,?_⟩⟩
  · filter_upwards [ht] with x hx
    have hi : x.2 ∈ Icc (-κ) (3*κ) := ⟨hx.2.2.1,by linarith [hx.2.2.2]⟩
    have hs : x.2/κ-2 ≤ 0 := sub_nonpos.mpr ((div_le_iff₀ hκ).mpr (by linarith [hx.2.2.2]))
    rw [← (hx.2.1 _ hi).2.1,hx.1 _ hi,Graph.source,Real.smoothTransition.zero_of_nonpos hs,
      _root_.sub_zero]
  filter_upwards [ht] with x hx he
  have hi : Icc x.2 (3*κ) ⊆ Icc (-κ) (3*κ) := Icc_subset_Icc_left hx.2.2.1
  exact k.positive (p := x.1) hκ ⟨(le_max_left ..).trans he.le,hx.2.2.2⟩
    (fun _ hu => (hx.2.1 _ (hi hu)).2.2 (he.trans_le hu.1))
    (fun _ hu => hx.1 _ (hi hu))

end CrossZero.UpperArc.Corner
