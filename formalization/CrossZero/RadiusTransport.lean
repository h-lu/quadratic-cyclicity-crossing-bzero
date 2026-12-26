module

public import CrossZero.RadiusApproach

@[expose] public section

/-! Pulling back a family of actual hyperbolic cycles, with the
two-sided Hausdorff error controlled on the original sphere. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Radius

variable {A : Aff} {Γ : Orbit} {X : QuadField} {G : Graphic}
  {c ε ρ : ℝ} {m : ℕ}

lemma move_le (he : 0 < ε) (ha : ∀ z : Plane,
    dist (poincareEmbed (A z)) (poincareEmbed z) < ε) (Γ : Orbit) :
    cycleHausdorffDist Γ (poincareEmbed '' (A '' Γ)) ≤ ε := by
  apply hausdorffDist_le_of_mem_dist he.le
  · rintro _ ⟨z,hz,rfl⟩
    exact ⟨_,mem_image_of_mem _ (mem_image_of_mem _ hz),(dist_comm _ _).trans_le (ha z).le⟩
  rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
  exact ⟨_,mem_image_of_mem _ hz,(ha z).le⟩

lemma transport (hc : 0 < c) (he : 0 < ε) (ha : ∀ z : Plane,
    dist (poincareEmbed (A z)) (poincareEmbed z) < ε)
    (hr : Realizes (X.pushforward A c) G m ρ) : Realizes X G m (ε+ρ) := by
  obtain ⟨γ,hi,hγ⟩ := hr
  refine ⟨fun i => A.symm '' γ i,A.symm.injective.image_injective.comp hi,fun i => ?_⟩
  let Γ := A.symm '' γ i
  have hE : A '' Γ = γ i := by
    rw [show Γ = A.symm '' γ i from rfl,Set.image_image]
    simp
  have hi' : IsLimitCycle (X.pushforward A c) (A '' Γ) ∧
      IsHyperbolic (X.pushforward A c) (A '' Γ) ∧ cycleHausdorffDist (A '' Γ) G < ρ :=
    hE.symm ▸ hγ i
  have hX := (QuadField.isLimitCycle_pushforward hc).mp hi'.1
  refine ⟨hX,(QuadField.isHyperbolic_pushforward hc _ _).mp hi'.2.1,?_⟩
  have hf := hausdorffEDist_ne_top_of_nonempty_of_bounded
    (hX.1.nonempty.image poincareEmbed) (hi'.1.1.nonempty.image poincareEmbed)
    ((periodicOrbit_isCompact hX.1).image continuous_poincareEmbed).isBounded
    ((periodicOrbit_isCompact hi'.1.1).image continuous_poincareEmbed).isBounded
  exact (hausdorffDist_triangle hf).trans_lt (add_lt_add_of_le_of_lt (move_le he ha Γ) hi'.2.2)

lemma pull_near {ρ : ℝ} (hr : 0 < ρ) : ∀ᶠ y : Z × Params in 𝓝 (z₀,0),
    Realizes y.2.field H 3 (ρ/2) → Realizes (pull y.1 y.2) H 3 ρ := by
  filter_upwards [diag_limit.eventually conjugacy,
    diag_limit.eventually (action_small (half_pos hr))] with y hc ha hy
  rw [par_diag] at hc
  have hm (z : Plane) :
      dist (poincareEmbed (affine (diag y.1 y.2) z)) (poincareEmbed z) < ρ/2 := by
    rw [← poincareAction_poincareEmbed]
    exact ha _
  rw [← hc.2] at hy
  simpa only [add_halves,pull] using transport hc.1 (half_pos hr) hm hy

end CrossZero.Radius
