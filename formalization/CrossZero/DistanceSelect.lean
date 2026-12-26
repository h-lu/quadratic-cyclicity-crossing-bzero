module

public import CrossZero.DistanceMatch

@[expose] public section

/-! Coefficient and trajectory errors for the selected families. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Distance

open Real

variable {d v r : ℝ}

lemma budget_data (hr : r ∈ Icc (1/√2) 1) :
    budget r ∈ Ioc (0:ℝ) 1 ∧ (1-budget r)^2+(budget r)^2 = r^2 := by
  have hp := (by positivity : (0:ℝ) < 1/√2).trans_le hr.1
  have hh := (sq_le_sq₀ (by positivity) hp.le).mpr hr.1
  rw [div_pow,one_pow,Real.sq_sqrt (by norm_num)] at hh
  have he : 0 ≤ 2*r^2-1 := by linarith
  have ht := sq_sqrt he
  have hb : √(2*r^2-1) ≤ 1 := sqrt_le_iff.mpr ⟨zero_le_one,by nlinarith [hr.2]⟩
  unfold budget
  exact ⟨⟨by positivity,by linarith⟩,by linarith⟩

lemma coefficient_price (hr : r ∈ Icc (1/√2) 1) (hd : 0 < d) :
    coeffDist d (Zfield (budget r*d)) = d*r := by
  have hp := (by positivity : (0:ℝ) < 1/√2).trans_le hr.1
  rw [coeffDist,← sq_eq_sq₀ (norm_nonneg _) (mul_pos hd hp).le,QuadField.norm_sq_eq]
  let v := budget r
  change (0-0:ℝ)^2 + (0-0)^2 + (-1 - -1)^2 + (-(v*d) - -d)^2 + (0-0)^2 +
    (v*d-0)^2 + (0-0)^2 + (1-1)^2 + (0-0)^2 + (0-0)^2 + (1-1)^2 + (0-0)^2 = _
  unfold v
  linear_combination d^2 * (budget_data hr).2

def Sample (r d : ℝ) (Y : QuadField) (γ : Fin 3 → Orbit) :=
  Function.Injective γ ∧
  (∀ j, IsLimitCycle Y (γ j) ∧ IsHyperbolic Y (γ j)) ∧
  |coeffDist d Y/d - r| ≤ d ∧ setDist d γ ≤ bound d (budget r)

lemma sample_of_price (hr : r ∈ Icc (1/√2) 1) (hd : 0 < d)
    {Y : QuadField} (he : dist Y (Zfield (budget r*d)) < d^2)
    (hy : Realizes Y (triangle (budget r*d)) 3 (d^2)) :
    ∃ γ, Sample r d Y γ := by
  obtain ⟨γ,hi,hγ⟩ := hy
  have hv := (budget_data hr).1
  refine ⟨γ,hi,fun j => ⟨(hγ j).1,(hγ j).2.1⟩,?_,setDist_le ?_⟩
  · have hh : |coeffDist d Y - coeffDist d (Zfield (budget r*d))| ≤
        dist Y (Zfield (budget r*d)) := by
      simp only [coeffDist,← dist_eq_norm]
      exact abs_dist_sub_le _ _ _
    rw [coefficient_price hr hd] at hh
    rw [show coeffDist d Y/d-r = (coeffDist d Y-d*r)/d by field_simp,
      abs_div,abs_of_pos hd,div_le_iff₀ hd]
    linarith
  intro j
  have hh := hausdorffEDist_ne_top_of_nonempty_of_bounded
    ((hγ j).1.1.nonempty.image poincareEmbed) (triangle_nonempty (mul_pos hv.1 hd))
    ((periodicOrbit_isCompact (hγ j).1.1).image continuous_poincareEmbed).isBounded
    (isCompact_univ.isBounded.subset (subset_univ _))
  have ha := compare_boundaries hd hv
  rw [hausdorffDist_comm] at ha
  exact (hausdorffDist_triangle hh).trans (add_le_add (hγ j).2.2.le ha)

theorem select (hr : r ∈ Icc (1/√2) 1) :
    ∃ (Y : ℝ → QuadField) (Γ : ℝ → Fin 3 → Orbit),
      ∀ᶠ d : ℝ in 𝓝[>] 0, Sample r d (Y d) (Γ d) := by
  have hv := (budget_data hr).1.1
  have ht : Tendsto (fun d => budget r*d) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (show Continuous (fun d => budget r*d) by fun_prop).continuousWithinAt
        (x := (0:ℝ)) (s := Ioi 0) |>.tendsto
    exact (eventually_mem_set.mpr self_mem_nhdsWithin).mono (fun d hd => mul_pos hv hd)
  have ha : ∀ᶠ d : ℝ in 𝓝[>] 0, ∃ Y γ, Sample r d Y γ := by
    filter_upwards [self_mem_nhdsWithin,ht.eventually fixed_triangle] with d hd hh
    have hp := sq_pos_of_pos (show 0 < d from hd)
    obtain ⟨Y,he,hy⟩ := hh _ hp _ (eventually_mem_set.mpr
      (ball_mem_nhds (Zfield (budget r*d)) hp))
    exact ⟨Y,sample_of_price hr hd he hy⟩
  choose! Y Γ hy using (fun d (h : ∃ Y γ, Sample r d Y γ) => h)
  exact ⟨Y,Γ,ha.mono hy⟩

end CrossZero.Distance
