module

public import CrossZero.DistanceDirection

@[expose] public section

/-! A putative Hausdorff error of order D forces the scale ratio
to agree with the limiting rescaled abscissa. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Distance

variable {c x a : ℝ}
variable {ι : Type*} {F : Filter ι} {U : Ultrafilter ι} {D : ι → ℝ}
  {Y : ι → QuadField} {Γ : ι → Fin 3 → Orbit} {r : ℝ}
namespace Family
variable (s : Family F D Y Γ)
include s

lemma small_error (he : ∀ᶠ i in F, setDist (D i) (Γ i)/D i ≤ a) :
    Tendsto (fun i => setDist (D i) (Γ i)/Real.sqrt (D i)) F (𝓝 0) := by
  have ht : Tendsto (fun i => a*Real.sqrt (D i)) F (𝓝 0) := by
    simpa using s.small.sqrt.const_mul a
  apply squeeze_zero' (Eventually.of_forall fun i =>
    div_nonneg (setDist_nonneg _ _) (Real.sqrt_nonneg _)) _ ht
  filter_upwards [he,s.positive] with i hi hd
  rw [div_le_iff₀ (Real.sqrt_pos.mpr hd),mul_assoc,← sq,Real.sq_sqrt hd.le]
  exact (div_le_iff₀ hd).mp hi

lemma side_ratio (hc : 0 < c) (hx : 0 ≤ x)
    (ht : Tendsto (fun i => abscissa c (Y i) (Γ i)) F (𝓝 x))
    (he : ∀ᶠ i in F, setDist (D i) (Γ i)/D i ≤ a) :
    Tendsto (fun i => size (Y i)/Real.sqrt (D i)) F (𝓝 x) := by
  obtain ⟨h₁,h₂,h₃⟩ := s.side_info hc hx ht
  have h₄ := s.small_error he
  have h₅ := h₂.sub h₄
  have h₆ := h₂.add h₄
  rw [sub_zero] at h₅
  rw [add_zero] at h₆
  let P := fun i => sidePoint c (Y i) (Γ i)
  have hb : Tendsto (fun i => alt (P i)/Real.sqrt (D i)) F (𝓝 (x/length x c)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h₅ h₆
    · filter_upwards [h₃] with i hi
      have hh : |alt (P i)-alt (mate (D i) (P i))| ≤ setDist (D i) (Γ i) :=
        (coord_le_dist _ _ 2).trans hi
      rw [← sub_div]
      exact div_le_div_of_nonneg_right (by unfold P at *; linarith [(abs_le.mp hh).1])
        (Real.sqrt_nonneg _)
    filter_upwards [h₃] with i hi
    have hh : |alt (P i)-alt (mate (D i) (P i))| ≤ setDist (D i) (Γ i) :=
      (coord_le_dist _ _ 2).trans hi
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by unfold P at *; linarith [(abs_le.mp hh).2])
      (Real.sqrt_nonneg _)
  have hl := length_pos x hc
  have h := hb.div h₁ (one_div_ne_zero hl.ne')
  rw [show x/length x c / (1/length x c) = x by field_simp] at h
  apply h.congr'
  filter_upwards [s.positive,s.size_pos] with i hd hs
  have hp : 0 < alt (P i) := poincareEmbed_val_2_pos _
  change alt (P i)/Real.sqrt (D i)/(alt (P i)/size (Y i)) = _
  field_simp

end Family
end CrossZero.Distance
