module

public import CrossZero.FourSigns
public import CrossZero.FixedSharp

@[expose] public section

/-! Three hyperbolic cycles at the fixed base zero. -/
noncomputable section
open Set Filter Topology Metric
namespace CrossZero

theorem Melnikov.ref_tendsto : Tendsto ref atTop (𝓝 (0:Params)) := by
  have hc : Tendsto c atTop (𝓝 0) := by
    have h := tendsto_inv_atTop_zero (𝕜 := ℝ)
    refine (show Tendsto (fun S : ℝ => S⁻¹ - (S⁻¹)^2) atTop (𝓝 0) by
      simpa using h.sub (h.pow 2)).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with S hS
    unfold c
    field_simp
  have hk : Tendsto (fun S => -c S) atTop (𝓝 0) := by simpa using hc.neg
  exact tendsto_const_nhds.prodMk_nhds (hk.prodMk_nhds tendsto_const_nhds)

/-- Attainment persists after imposing any neighbourhood of the zero parameter. -/
theorem Params.zero_shots {M : ℝ} (hM : 64 ≤ M) {P : Params → Prop}
    (hp : ∀ᶠ p in 𝓝 (0:Params), P p) :
    ∃ p : Params, P p ∧ p.B = 0 ∧ p.k < 0 ∧ p.SimpleShots 3 M := by
  obtain ⟨S,hS,h,h'⟩ := ((eventually_gt_atTop (1:ℝ)).and
    ((Melnikov.saddle_realization hM).and
      (Melnikov.ref_tendsto.eventually (eventually_eventually_nhds.mpr hp)))).exists
  obtain ⟨p,hu,hb,hk,hr⟩ := h P h'
  exact ⟨p,hu,hb,hk.trans_lt (neg_neg_of_pos (Melnikov.c_pos hS)),hr⟩

theorem zero_sharp : SharpAt 0 3 := by
  intro ε hε
  obtain ⟨M,hM,hs⟩ := Params.realizes_of_simple hε
  have h : ∀ᶠ p : Params in 𝓝 0, ‖p.field-X_B 0‖ < ε := by
    simpa [dist_eq_norm] using (Params.field_continuous.tendsto 0).eventually
      (ball_mem_nhds _ hε)
  obtain ⟨p,⟨hp,he⟩,hb,_,hr⟩ := Params.zero_shots hM (h.and hs)
  refine ⟨p.field,(Y_p20 _ _ _ _ _).trans hb,hp,?_⟩
  rw [boundary,ite_eq_right (lt_irrefl _)]
  exact he 3 hr

theorem zero_sharp_sequence :
    ∃ X : ℕ → QuadField, (∀ j, (X j).p20 = 0) ∧
      Tendsto X atTop (𝓝 (X_B 0)) ∧
      ∀ ε > 0, ∀ᶠ j in atTop, Realizes (X j) H 3 ε := by
  simpa [boundary] using sharpAt_iff_sequence.mp zero_sharp

theorem three_le_cyclicity_zero : 3 ≤ cyclicity 0 := zero_sharp.le_cyclicity

end CrossZero
