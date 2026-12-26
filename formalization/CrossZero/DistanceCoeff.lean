module

public import CrossZero.DistanceFamily

@[expose] public section

/-! First lower bound of Theorem 4, including families with an
infinite coefficient ratio. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Distance

variable {ι : Type*} {F : Filter ι} {U : Ultrafilter ι} {D : ι → ℝ}
  {Y : ι → QuadField} {Γ : ι → Fin 3 → Orbit} {r : ℝ}

lemma Lower.liminf {f : ι → ℝ} (h : Lower F f r) :
    (r : EReal) ≤ Filter.liminf (fun i => (f i : EReal)) F := by
  apply (le_liminf_iff).mpr
  intro a ha
  obtain ⟨b,hb,hbr⟩ := EReal.lt_iff_exists_real_btwn.mp ha
  exact (h b (EReal.coe_lt_coe_iff.mp hbr)).mono fun i hi =>
    hb.trans (EReal.coe_lt_coe_iff.mpr hi)

lemma radius_ratio : Tendsto (fun d => Radius.Rall d / d) (𝓝[>] 0) (𝓝 (1/Real.sqrt 2)) := by
  have hd : Tendsto (fun d : ℝ => d^3) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))).pow 3
  have h := Radius.free_relative.trans_tendsto hd
  have hc : Tendsto (fun d : ℝ => 1-3/16*d^2) (𝓝[>] 0) (𝓝 1) := by
    have ht : Continuous (fun d : ℝ => 1-3/16*d^2) := by fun_prop
    simpa using (ht.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have he := (h.add hc).div_const (Real.sqrt 2)
  rw [zero_add] at he
  apply he.congr'
  filter_upwards [self_mem_nhdsWithin] with d hD
  change 0 < d at hD
  rw [sub_add_cancel]
  field_simp

lemma Family.coeff_lower (s : Family F D Y Γ) :
    Lower F (fun i => coeffDist (D i) (Y i) / D i) (1/Real.sqrt 2) := by
  intro a ha
  filter_upwards [s.positive,s.radius_lower,(radius_ratio.comp s.right).eventually
    (lt_mem_nhds ha)] with i hd hi h
  exact h.trans (div_lt_div_of_pos_right hi hd)

end CrossZero.Distance
