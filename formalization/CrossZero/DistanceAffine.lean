module

public import CrossZero.DistanceTrade
public import CrossZero.TriangleRealize

@[expose] public section

/-! Uniform continuity on the closed hemisphere transports arbitrarily
accurate approximations through a fixed nonsingular affine change. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Distance

open Radius

lemma continuous_action (A : Aff) : Continuous (poincareAction A) := by
  have hu (i : Fin 3) : Continuous (fun u : PoincareDisc => u.val i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp PoincareDisc.continuous_val
  have hl : Continuous A.linear := A.linear.toLinearMap.continuous_of_finiteDimensional
  have hv : Continuous (fun u : PoincareDisc =>
      A.linear (u.val 0,u.val 1) + u.val 2 • A (0,0)) :=
    (hl.comp ((hu 0).prodMk (hu 1))).add ((hu 2).smul continuous_const)
  have hc : Continuous (poincareActionVec A) := continuous_vec3 hv.fst hv.snd (hu 2)
  have hn : Continuous (fun u => (‖poincareActionVec A u‖)⁻¹ • poincareActionVec A u) :=
    (hc.norm.inv₀ (fun u => norm_ne_zero_iff.mpr (poincareActionVec_ne_zero A u))).smul hc
  have hsub : Continuous (fun u =>
      PoincareDisc.toSphereSubHomeomorph (poincareAction A u)) := hn.subtype_mk _
  exact PoincareDisc.toSphereSubHomeomorph.symm.continuous.comp hsub

lemma image_close (A : Aff) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ G K : Graphic, G.Nonempty → K.Nonempty → hausdorffDist G K < δ →
      hausdorffDist (poincareAction A '' G) (poincareAction A '' K) < ε := by
  obtain ⟨δ,hd,hh⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous (continuous_action A)) (ε/2) (half_pos he)
  refine ⟨δ,hd,fun G K hg hk h => ?_⟩
  have hf := hausdorffEDist_ne_top_of_nonempty_of_bounded hg hk
    (isCompact_univ.isBounded.subset (subset_univ G))
    (isCompact_univ.isBounded.subset (subset_univ K))
  refine lt_of_le_of_lt (hausdorffDist_le_of_mem_dist (half_pos he).le ?_ ?_) (half_lt_self he)
  · rintro _ ⟨z,hz,rfl⟩
    obtain ⟨w,hw,h'⟩ := exists_dist_lt_of_hausdorffDist_lt hz h hf
    exact ⟨_,mem_image_of_mem _ hw,(hh h').le⟩
  rintro _ ⟨z,hz,rfl⟩
  rw [hausdorffDist_comm] at h
  rw [hausdorffEDist_comm] at hf
  obtain ⟨w,hw,h'⟩ := exists_dist_lt_of_hausdorffDist_lt hz h hf
  exact ⟨_,mem_image_of_mem _ hw,(hh h').le⟩

theorem affine_close (A : Aff) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ (X : QuadField) (c : ℝ) (G : Graphic), 0 < c → G.Nonempty →
      Realizes (X.pushforward A c) G 3 δ →
      Realizes X (poincareAction A.symm '' G) 3 ε := by
  obtain ⟨δ,hd,hh⟩ := image_close A.symm he
  refine ⟨δ,hd,?_⟩
  rintro X c G hc hg ⟨γ,hi,hγ⟩
  refine ⟨fun i => A.symm '' γ i,A.symm.injective.image_injective.comp hi,fun i => ?_⟩
  let Γ := A.symm '' γ i
  have hE : A '' Γ = γ i := by
    rw [show Γ = A.symm '' γ i from rfl,Set.image_image]
    simp
  obtain ⟨hl,hy,hz⟩ := hγ i
  have hc' := hh _ _ (hl.1.nonempty.image poincareEmbed) hg hz
  have he' : poincareAction A.symm '' (poincareEmbed '' γ i) = poincareEmbed '' Γ := by
    unfold Γ
    rw [image_image,image_image]
    simp only [poincareAction_poincareEmbed]
  rw [he'] at hc'
  rw [← hE] at hl hy
  exact ⟨(QuadField.isLimitCycle_pushforward hc).mp hl,
    (QuadField.isHyperbolic_pushforward hc _ _).mp hy,hc'⟩

end CrossZero.Distance
