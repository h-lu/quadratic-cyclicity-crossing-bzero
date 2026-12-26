module

public import CrossZero.Transfer
public import CrossZero.ChainLimit

@[expose] public section

/-! Fixed-base upper bounds and the meaning of the infimum over
neighbourhoods in Theorem 1. -/
noncomputable section
open Filter Set Topology Metric
namespace CrossZero

lemma eventually_base {P : Params → Prop} (h : ∀ᶠ p : Params in 𝓝 0, P p) :
    ∀ᶠ B : ℝ in 𝓝 0, ∀ᶠ p : Params in 𝓝 (base B), P p :=
  (base_continuous.tendsto 0).eventually (eventually_eventually_nhds.mpr h)

lemma Params.near_fixed (B : ℝ) :
    ∀ᶠ p : Params in 𝓝 (base B), p.n ≤ fixedCount B := by
  unfold fixedCount
  split
  · next hB =>
      have h : ContinuousAt (fun p : Params => Bstar p.k) (base B) :=
        (show ContinuousAt Bstar (base B).k from continuousAt_Bstar_zero).comp
          (show ContinuousAt k (base B) by unfold k; fun_prop)
      have he : (base B).B < Bstar (base B).k := by
        change B < Bstar 0
        rwa [Bstar_zero]
      filter_upwards [continuousAt_fst.eventually (gt_mem_nhds
        (show (base B).1 < 0 from hB)),continuousAt_fst.eventually_lt h he] with p hp hs
      exact bound_le_two (le_of_lt hp) hs.le
  exact Eventually.of_forall fun p => bound_le_three p.B p.k p.α

theorem fixed_geometric :
    ∃ ρ > 0, ∀ᶠ B in 𝓝 (0:ℝ), ∀ᶠ X in 𝓝 (X_B B),
      geometricCount X (InTube (boundary B) ρ) ≤ 3 := by
  obtain ⟨ρ,hρ,η,hη,h⟩ := uniform_geometric
  have hu : ∀ᶠ X in 𝓝 (X_B 0), geometricCount X (InTube H ρ) ≤ 3 := by
    apply Metric.eventually_nhds_iff.mpr
    exact ⟨η,hη,fun X hX => h X (by rwa [dist_eq_norm] at hX)⟩
  refine ⟨_,half_pos hρ,?_⟩
  filter_upwards [boundary_tube hρ,
    (continuous_X_B.tendsto 0).eventually (eventually_eventually_nhds.mpr hu)] with B ht he
  filter_upwards [he] with X hX
  exact (geometricCount_mono (fun Γ _ => ht Γ)).trans hX

lemma cyclicity_le_of_eventually {B ρ : ℝ} {m : ℕ∞} (hρ : 0 < ρ)
    (h : ∀ᶠ X in 𝓝 (X_B B), N X (boundary B) ρ ≤ m) : cyclicity B ≤ m := by
  obtain ⟨η,hη,hh⟩ := Metric.eventually_nhds_iff.mp h
  exact iInf_le_of_le η (iInf_le_of_le hη (iInf_le_of_le ρ (iInf_le_of_le hρ
    (iSup_le fun X => iSup_le fun hX => hh (show dist X (X_B B) < η by rwa [dist_eq_norm])))))

theorem UniformUpper.fixed_three (h : UniformUpper) :
    ∀ᶠ B in 𝓝 (0:ℝ), cyclicity B ≤ 3 := by
  obtain ⟨ρ,hρ,η,hη,he⟩ := h
  have hu : ∀ᶠ X in 𝓝 (X_B 0), N X H ρ ≤ 3 := by
    apply Metric.eventually_nhds_iff.mpr
    exact ⟨η,hη,fun X hX => he X (by rwa [dist_eq_norm] at hX)⟩
  filter_upwards [boundary_tube hρ,
    (continuous_X_B.tendsto 0).eventually (eventually_eventually_nhds.mpr hu)] with B ht h'
  apply cyclicity_le_of_eventually (half_pos hρ)
  exact h'.mono fun X hX => (N_mono (fun Γ _ => ht Γ)).trans hX

/-- The dependence of the coefficient neighbourhood on the fixed
negative base is essential. The tube radius can be kept uniform. -/
theorem ProjectionUpper.fixed_estimate (h : ProjectionUpper) :
    ∃ ρ > 0, ∀ᶠ B in 𝓝 (0:ℝ), ∀ᶠ X in 𝓝 (X_B B), N X (boundary B) ρ ≤ fixedCount B := by
  obtain ⟨ρ,hρ,he⟩ := Params.projectionUpper_iff_tube.mp h
  refine ⟨_,half_pos (half_pos hρ),?_⟩
  filter_upwards [gt_mem_nhds (show (0:ℝ)<1 by norm_num),eventually_base he,
    boundary_tube (half_pos hρ)] with B hB hp ht
  obtain ⟨p,hl,hu⟩ := chart_count_transport hB hρ
  filter_upwards [hl.eventually hp,hl.eventually (Params.near_fixed B),hu] with X hx hn ha
  exact (N_mono (fun Γ _ => ht Γ)).trans ((ha H).1.trans (hx.trans (ENat.natCast_le_natCast.mpr hn)))

theorem ProjectionUpper.fixed_upper (h : ProjectionUpper) :
    ∀ᶠ B in 𝓝 (0:ℝ), cyclicity B ≤ fixedCount B := by
  obtain ⟨ρ,hρ,he⟩ := h.fixed_estimate
  exact he.mono fun _ h' => cyclicity_le_of_eventually hρ h'

end CrossZero
