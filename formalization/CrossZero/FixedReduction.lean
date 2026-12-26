module

public import CrossZero.PositiveSharp
public import CrossZero.Saturation

@[expose] public section

/-! The exact outstanding upper bounds, using discreteness of finite multiplicities. -/
noncomputable section
open Set Filter Topology Metric
namespace CrossZero

theorem cyclicity_le_iff {B : ℝ} {m : ℕ} :
    cyclicity B ≤ m ↔ ∃ ρ > 0, ∃ η > 0, ∀ X : QuadField,
      ‖X - X_B B‖ < η → N X (boundary B) ρ ≤ m := by
  constructor
  · intro h
    have h' := (ENat.lt_add_one_iff (ENat.natCast_ne_top m)).mpr h
    unfold cyclicity at h'
    simp only [iInf_lt_iff] at h'
    obtain ⟨η,hη,ρ,hρ,ha⟩ := h'
    refine ⟨ρ,hρ,η,hη,fun X hX => ?_⟩
    exact (le_iSup₂ (f := fun (Y : QuadField) (_ : ‖Y-X_B B‖ < η) =>
      N Y (boundary B) ρ) X hX).trans ((ENat.lt_add_one_iff (ENat.natCast_ne_top m)).mp ha)
  rintro ⟨ρ,hρ,η,hη,h⟩
  apply cyclicity_le_of_eventually hρ
  exact Metric.eventually_nhds_iff.mpr ⟨η,hη,fun X hX => h X (by rwa [dist_eq_norm] at hX)⟩

theorem cyclicity_zero_le_iff : cyclicity 0 ≤ 3 ↔ UniformUpper := by
  simpa [UniformUpper,boundary] using cyclicity_le_iff (B := 0) (m := 3)

theorem theorem1_iff :
    Theorem1 ↔ UniformUpper ∧ ∀ᶠ B in 𝓝[<] (0 : ℝ), cyclicity B ≤ 2 := by
  constructor
  · rintro ⟨h,_,r,hr,he⟩
    refine ⟨h,eventually_nhdsWithin_iff.mpr ?_⟩
    filter_upwards [ball_mem_nhds (0:ℝ) hr] with B hb hn
    simpa [fixedCount,show B < 0 from hn] using (he B (by simpa using hb)).1.le
  rintro ⟨h,hn⟩
  refine ⟨h,zero_sharp,?_⟩
  have ha : ∀ᶠ B in 𝓝 (0:ℝ), cyclicity B = fixedCount B ∧ SharpAt B (fixedCount B) := by
    filter_upwards [h.fixed_three,eventually_nhdsWithin_iff.mp hn,
      ball_mem_nhds (0:ℝ) (show (0:ℝ)<1/64 by norm_num)] with B hu hs hb
    have hl := fixed_sharp (B := B) (le_of_lt (by simpa using hb))
    refine ⟨le_antisymm ?_ hl.le_cyclicity,hl⟩
    by_cases hB : B < 0
    · simpa [fixedCount,hB] using hs hB
    simpa [fixedCount,hB] using hu
  obtain ⟨r,hr,he⟩ := Metric.eventually_nhds_iff.mp ha
  exact ⟨r,hr,fun B hB => he (by simpa using hB)⟩

theorem fixed_saturated_sequence :
    ∃ ρ > 0, ∀ᶠ B in 𝓝[≥] (0:ℝ), ∃ X : ℕ → QuadField,
      (∀ j, (X j).p20 = B) ∧ Tendsto X atTop (𝓝 (X_B B)) ∧
      (∀ ε > 0, ∀ᶠ j in atTop, Realizes (X j) H 3 ε) ∧
      ∀ᶠ j in atTop, N (X j) H ρ = 3 ∧
        ∀ Γ, IsLimitCycle (X j) Γ → InTube H ρ Γ → IsHyperbolic (X j) Γ := by
  obtain ⟨ρ,hρ,he⟩ := fixed_geometric
  refine ⟨ρ,hρ,eventually_nhdsWithin_iff.mpr ?_⟩
  filter_upwards [he,ball_mem_nhds (0:ℝ) (show (0:ℝ)<1/64 by norm_num)] with B hg hb hB
  have hn : ¬ B < 0 := not_lt.mpr hB
  have ha := fixed_sharp_sequence (B := B) (le_of_lt (by simpa using hb))
  simp only [boundary,fixedCount,ite_eq_right hn] at ha hg
  obtain ⟨X,hX,ht,hs⟩ := ha
  refine ⟨X,hX,ht,hs,?_⟩
  filter_upwards [ht.eventually hg,hs ρ hρ] with j hj h'
  have hu := h'.exact_count nonempty_hemicycle isCompact_hemicycle (by simpa using hj)
  exact ⟨hu.1,fun Γ hΓ hΓ' => (hu.2 Γ hΓ hΓ').1⟩

end CrossZero
