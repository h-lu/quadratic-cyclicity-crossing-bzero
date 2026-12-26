module

public import CrossZero.Normalization
public import CrossZero.NestCount

@[expose] public section

/-! Both counts are transported through a near-identity change of
coordinates. The two counts are kept separate throughout. -/
noncomputable section
open Set Filter Metric Topology
namespace CrossZero

variable {B ρ : ℝ} {X : QuadField} {P Q : Orbit → Prop} {A : Aff} {c : ℝ}

lemma geometricCount_push_le (hc : 0 < c)
    (h : ∀ Γ : Orbit, P Γ → Q (A '' Γ)) :
    geometricCount X P ≤ geometricCount (X.pushforward A c) Q := by
  refine encard_le_encard_of_injOn (f := fun Γ => A '' Γ) ?_ ?_
  · exact fun Γ hΓ => ⟨(QuadField.isLimitCycle_pushforward hc).mpr hΓ.1,h Γ hΓ.2⟩
  exact A.injective.image_injective.injOn

lemma counted_push_le (hc : 0 < c) (h : ∀ Γ : Orbit, P Γ → Q (A '' Γ)) :
    cycleMultiplicityIn X P ≤ cycleMultiplicityIn (X.pushforward A c) Q := by
  rw [cycleMultiplicityIn_pushforward hc X (P := fun Γ => Q (A '' Γ)) (fun _ => Iff.rfl)]
  unfold cycleMultiplicityIn
  exact iSup_le fun s => iSup_le fun hs =>
    le_iSup_of_le s (le_iSup_of_le (fun Γ hΓ => ⟨(hs Γ hΓ).1,h Γ (hs Γ hΓ).2⟩) le_rfl)

lemma InTube.push {G : Graphic} {Γ : Orbit} {r : ℝ} (h : InTube G r Γ)
    (hA : ∀ u : PoincareDisc, dist (poincareAction A u) u < ρ) :
    InTube G (r + ρ) (A '' Γ) := by
  rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
  change infDist (poincareEmbed (A z)) G < _
  rw [← poincareAction_poincareEmbed]
  exact lt_of_le_of_lt infDist_le_infDist_add_dist
    (add_lt_add (show infDist (poincareEmbed z) G < r from h (mem_image_of_mem _ hz)) (hA _))

lemma chart_count_transport (hB : B < 1) (hρ : 0 < ρ) :
    ∃ p : QuadField → Params, Tendsto p (𝓝 (X_B B)) (𝓝 (base B)) ∧
      ∀ᶠ X in 𝓝 (X_B B), ∀ G : Graphic,
        N X G (ρ/2) ≤ N (p X).field G ρ ∧
        geometricCount X (InTube G (ρ/2)) ≤ geometricCount (p X).field (InTube G ρ) := by
  obtain ⟨p,A,c,hp,he,hu⟩ := charts hB
  refine ⟨p,hp,?_⟩
  filter_upwards [he,hu _ (half_pos hρ)] with X hx ha G
  rw [← hx.2]
  have ht (Γ : Orbit) (hΓ : InTube G (ρ/2) Γ) : InTube G ρ (A X '' Γ) := by
    simpa only [add_halves] using hΓ.push ha
  exact ⟨counted_push_le hx.1 ht,geometricCount_push_le hx.1 ht⟩

lemma N_le_geometricCount (h : ∀ Γ, IsLimitCycle X Γ → P Γ → IsHyperbolic X Γ) :
    cycleMultiplicityIn X P ≤ geometricCount X P := by
  refine iSup_le fun s => iSup_le fun hs => ?_
  have he : ∀ Γ ∈ s, limitCycleMultiplicity X Γ = 1 :=
    fun Γ hΓ => (isHyperbolic_iff_limitCycleMultiplicity_eq_one (hs Γ hΓ).1.1).mp
      (h Γ (hs Γ hΓ).1 (hs Γ hΓ).2)
  rw [Finset.sum_congr rfl he,Finset.sum_const,nsmul_one,← encard_coe_eq_coe_finsetCard]
  exact encard_mono fun Γ hΓ => hs Γ hΓ

/-- An unconditional geometric bound in the *full* coefficient space. -/
theorem uniform_geometric :
    ∃ ρ > 0, ∃ η > 0, ∀ X : QuadField, ‖X-X_B 0‖ < η →
      geometricCount X (InTube H ρ) ≤ 3 := by
  have hρ := captureRadius_pos (M := 64) (by norm_num)
  obtain ⟨p,hp,ht⟩ := chart_count_transport (B := 0) (by norm_num) hρ
  rw [base_zero] at hp
  obtain ⟨η,hη,he⟩ := Metric.eventually_nhds_iff.mp (ht.and (hp.eventually Params.tube_geometric))
  refine ⟨_,half_pos hρ,η,hη,fun X hX => ?_⟩
  obtain ⟨ha,hb⟩ := he (show dist X (X_B 0) < η by rwa [dist_eq_norm])
  exact (ha H).2.trans hb

theorem uniform_hyperbolic_upper :
    ∃ ρ > 0, ∃ η > 0, ∀ X : QuadField, ‖X-X_B 0‖ < η →
      (∀ Γ, IsLimitCycle X Γ → InTube H ρ Γ → IsHyperbolic X Γ) → N X H ρ ≤ 3 := by
  obtain ⟨ρ,hρ,η,hη,h⟩ := uniform_geometric
  exact ⟨ρ,hρ,η,hη,fun X hx hh => (N_le_geometricCount hh).trans (h X hx)⟩

/-- This reduction transfers *multiplicities* without a hyperbolicity
hypothesis. The upper estimate for normalized fields is still needed. -/
theorem normalized_upper_iff :
    UniformUpper ↔ ∃ ρ > 0, ∀ᶠ p : Params in 𝓝 0, N p.field H ρ ≤ 3 := by
  constructor
  · rintro ⟨ρ,hρ,η,hη,h⟩
    have ht : Tendsto Params.field (𝓝 0) (𝓝 (X_B 0)) := by
      simpa using Params.field_continuous.tendsto 0
    refine ⟨ρ,hρ,?_⟩
    filter_upwards [ht.eventually (ball_mem_nhds (X_B 0) hη)] with p hp
    exact h _ (by rwa [dist_eq_norm] at hp)
  · rintro ⟨ρ,hρ,h⟩
    obtain ⟨p,hp,ht⟩ := chart_count_transport (B := 0) (by norm_num) hρ
    rw [base_zero] at hp
    obtain ⟨η,hη,he⟩ := Metric.eventually_nhds_iff.mp (ht.and (hp.eventually h))
    refine ⟨_,half_pos hρ,η,hη,fun X hX => ?_⟩
    obtain ⟨ha,hb⟩ := he (show dist X (X_B 0) < η by rwa [dist_eq_norm])
    exact (ha H).1.trans hb

theorem ProjectionUpper.uniform (h : ProjectionUpper) : UniformUpper := by
  obtain ⟨ρ,hρ,he⟩ := Params.projectionUpper_iff_tube.mp h
  refine normalized_upper_iff.mpr ⟨ρ,hρ,?_⟩
  filter_upwards [he] with p hp
  exact hp.trans (by exact_mod_cast bound_le_three p.B p.k p.α)

end CrossZero
