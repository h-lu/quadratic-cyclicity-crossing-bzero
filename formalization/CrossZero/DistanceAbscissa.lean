module

public import CrossZero.DistanceSample

@[expose] public section

/-! Horizontal limits at any fixed positive value of c. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Distance

open Radius
variable {c : ℝ}
variable {ι : Type*} {F : Filter ι} {U : Ultrafilter ι} {D : ι → ℝ}
  {Y : ι → QuadField} {Γ : ι → Fin 3 → Orbit} {r : ℝ}
namespace Family
variable (s : Family F D Y Γ)
include s

lemma compact_sample (hc : 0 < c) : ∀ᶠ i in F, abscissa c (Y i) (Γ i) ∈ Icc (-1:ℝ) 2 := by
  filter_upwards [s.sample_upper hc (show 1 < (2:ℝ) by norm_num),
    s.sample_lower hc (show (-1:ℝ) < 0 by norm_num)] with i hl hr
  exact ⟨hr.le,hl.le⟩

lemma sample_limit (hc : 0 < c) (hb : ∀ᶠ i in F, (principal (Y i)).B ≤ 0)
    (ha : Tendsto (fun i => (principal (Y i)).α/size (Y i)) F (𝓝 0)) :
    Tendsto (fun i => abscissa c (Y i) (Γ i)) F (𝓝 1) := by
  refine tendsto_order.mpr ⟨fun a h => ?_,fun a h => s.sample_upper hc h⟩
  obtain ⟨A,hA,hA'⟩ := exists_between (max_lt h zero_lt_one)
  have hA₀ := (le_max_right ..).trans_lt hA
  have hA₁ := (le_max_left ..).trans_lt hA
  have hu : Tendsto (fun i => A-c*size (Y i)) F (𝓝 A) := by
    simpa using (s.size_zero.const_mul c).const_sub A
  have ht : Tendsto (fun i => (principal (Y i)).α/size (Y i)*A) F (𝓝 0) := by
    simpa using ha.mul_const A
  have hε := half_pos (sub_pos.mpr hA')
  filter_upwards [s.joint.eventually (lower_wall hc hA'),s.row,s.at_sample hc,hb,
    ht.eventually (gt_mem_nhds hε),s.scaled_lower hε (by linarith),
    hu.eventually (lt_mem_nhds hA₁)] with i hg hr hz hB hs he hv
  exact hv.trans_le (hg hr hB hs.le he _ _ hz)

end Family

lemma compact_limit (s : Family (U : Filter ι) D Y Γ) (hc : 0 < c) :
    ∃ x ∈ Icc (0:ℝ) 1, Tendsto (fun i => abscissa c (Y i) (Γ i)) (U : Filter ι) (𝓝 x) := by
  obtain ⟨x,_,h⟩ := ultra_limit isCompact_Icc (s.compact_sample hc)
  refine ⟨x,⟨?_,?_⟩,h⟩
  · by_contra! hx
    obtain ⟨a,ha,ha'⟩ := exists_between hx
    obtain ⟨_,h₁,h₂⟩ := ((h.eventually (gt_mem_nhds ha)).and (s.sample_lower hc ha')).exists
    exact h₁.not_ge h₂.le
  by_contra! hx
  obtain ⟨a,ha,ha'⟩ := exists_between hx
  obtain ⟨_,h₁,h₂⟩ := ((h.eventually (lt_mem_nhds ha')).and (s.sample_upper hc ha)).exists
  exact h₁.not_ge h₂.le

end CrossZero.Distance
