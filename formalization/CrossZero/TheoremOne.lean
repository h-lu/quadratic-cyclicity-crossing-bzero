module

public import CrossZero.CornerComplete

@[expose] public section

/-! Theorem 1, in both the neighbourhood form and the sequence
form. All fields in the upper estimate range over the full twelve
real coefficients; the witnessing fields keep the original x²
coefficient fixed. -/
noncomputable section
open Set Filter Topology
namespace CrossZero

theorem theorem1 : Theorem1 := theorem1_iff_uniform_upper.mpr uniform_upper

theorem fixed_bases : FixedBases := theorem1.2.2

theorem cyclicity_zero : cyclicity 0 = 3 :=
  le_antisymm (cyclicity_zero_le_iff.mpr uniform_upper) three_le_cyclicity_zero

theorem fixed_positive : ∀ᶠ B in 𝓝[>] (0:ℝ), cyclicity B = 3 ∧ SharpAt B 3 := by
  obtain ⟨r,hr,hh⟩ := fixed_bases
  filter_upwards [Ioo_mem_nhdsGT hr] with B hb
  simpa [fixedCount,not_lt.mpr hb.1.le] using hh B (by rw [abs_of_pos hb.1];exact hb.2)

theorem theorem1_sequence :
    (∃ ρ > 0, ∃ η > 0, ∀ X : QuadField, ‖X - X_B 0‖ < η → N X H ρ ≤ 3) ∧
    (∃ X : ℕ → QuadField, (∀ j, (X j).p20 = 0) ∧ Tendsto X atTop (𝓝 (X_B 0)) ∧
      ∀ ε > 0, ∀ᶠ j in atTop, Realizes (X j) H 3 ε) ∧
    (∃ r > 0, ∀ B : ℝ, |B| < r →
      cyclicity B = (if B < 0 then 2 else 3 : ℕ∞) ∧
      ∃ X : ℕ → QuadField, (∀ j, (X j).p20 = B) ∧ Tendsto X atTop (𝓝 (X_B B)) ∧
        ∀ ε > 0, ∀ᶠ j in atTop, Realizes (X j) (boundary B) (if B < 0 then 2 else 3) ε) := by
  obtain ⟨r,hr,hh⟩ := fixed_bases
  refine ⟨uniform_upper,zero_sharp_sequence,r,hr,fun B hb => ?_⟩
  obtain ⟨he,hs⟩ := hh B hb
  exact ⟨by simpa [fixedCount,apply_ite Nat.cast] using he,sharpAt_iff_sequence.mp hs⟩

end CrossZero
