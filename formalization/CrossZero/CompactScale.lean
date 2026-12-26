module

public import CrossZero.PhysicalScale

@[expose] public section

/-! Compactification of two coefficients of degrees 1 and 2
relative to an independent positive scale. -/
noncomputable section
open Set Filter Topology
namespace CrossZero

variable {ι : Type*} {F : Filter ι} {U : Ultrafilter ι} {P : ι → Prop}

lemma by_ultra (h : ∀ U : Ultrafilter ι, ↑U ≤ F → ∀ᶠ i in (U : Filter ι), P i) :
    ∀ᶠ i in F, P i := by
  by_contra hh
  have hn : ∃ᶠ i in F, ¬P i := not_eventually.mp hh
  obtain ⟨U,hU⟩ := exists_ultrafilter_iff.mpr (frequently_iff_neBot.mp hn)
  obtain ⟨hl,hr⟩ := le_inf_iff.mp hU
  have he : ∀ᶠ i in (U : Filter ι), ¬P i := le_principal_iff.mp hr
  obtain ⟨_,hp,hq⟩ := ((h U hl).and he).exists
  exact hq hp

lemma ultra_limit {X : Type*} [TopologicalSpace X] {K : Set X} {f : ι → X} (hc : IsCompact K)
    (hf : ∀ᶠ i in (U : Filter ι), f i ∈ K) :
    ∃ x ∈ K, Tendsto f (U : Filter ι) (𝓝 x) := by
  have hh : ↑(U.map f) ≤ 𝓟 K := by
    rw [Ultrafilter.coe_map]
    exact tendsto_principal.mpr hf
  simpa only [Ultrafilter.coe_map,Tendsto] using hc.ultrafilter_le_nhds _ hh

namespace Scale

def size (h b g : ℝ) := max h (max |b| (Real.sqrt |g|))

variable {h b g : ℝ}

lemma bounds (hh : 0 < h) :
    let L := size h b g
    0 < L ∧ h/L ∈ Icc (0:ℝ) 1 ∧ b/L ∈ Icc (-1:ℝ) 1 ∧ g/L^2 ∈ Icc (-1:ℝ) 1 ∧
    max (h/L) (max |b/L| |g/L^2|) = 1 := by
  intro L
  have he : max h (max |b| (Real.sqrt |g|)) = L := rfl
  have h₀ := le_max_left h (max |b| (Real.sqrt |g|))
  have h₁ : |b| ≤ L := (le_max_left ..).trans (le_max_right ..)
  have h₂ : Real.sqrt |g| ≤ L := (le_max_right ..).trans (le_max_right ..)
  have hL : 0 < L := hh.trans_le h₀
  have h₃ : |g| ≤ L^2 := (Real.sq_sqrt (abs_nonneg g)).symm.trans_le
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) h₂ 2)
  have ha : h/L ≤ 1 := (div_le_one hL).mpr h₀
  have hb : |b/L| ≤ 1 := by rw [abs_div,abs_of_pos hL];exact (div_le_one hL).mpr h₁
  have hg : |g/L^2| ≤ 1 := by rw [abs_div,abs_of_pos (pow_pos hL 2)];exact (div_le_one (pow_pos hL 2)).mpr h₃
  refine ⟨hL,⟨(div_pos hh hL).le,ha⟩,abs_le.mp hb,abs_le.mp hg,
    le_antisymm (max_le ha (max_le hb hg)) ?_⟩
  rcases max_choice h (max |b| (Real.sqrt |g|)) with q|q
  · exact le_max_of_le_left ((one_le_div hL).mpr q.le)
  apply le_max_of_le_right
  rcases max_choice |b| (Real.sqrt |g|) with t|t
  · apply le_max_of_le_left
    rw [abs_div,abs_of_pos hL]
    exact (one_le_div hL).mpr (q.trans t).le
  apply le_max_of_le_right
  rw [abs_div,abs_of_pos (pow_pos hL 2)]
  exact (one_le_div (pow_pos hL 2)).mpr
    ((congrArg (·^2) (q.trans t)).trans (Real.sq_sqrt (abs_nonneg g))).le

end Scale
end CrossZero
