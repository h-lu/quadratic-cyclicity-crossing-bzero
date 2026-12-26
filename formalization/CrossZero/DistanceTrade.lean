module

public import CrossZero.DistanceTight

@[expose] public section

/-! The tradeoff bound in the great-circle Hausdorff metric. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Distance

variable {ι : Type*} {F : Filter ι} {U : Ultrafilter ι} {D : ι → ℝ}
  {Y : ι → QuadField} {Γ : ι → Fin 3 → Orbit} {r : ℝ}

lemma Family.trade_lower (s : Family F D Y Γ) (hr : r ≤ 1)
    (ht : Tendsto (fun i => coeffDist (D i) (Y i)/D i) F (𝓝 r)) :
    Lower F (fun i => setDist (D i) (Γ i)/Real.sqrt (D i)) (trade r) := by
  intro a ha
  rcases hr.eq_or_lt with h|h
  · have hh : trade r = 0 := by rw [h]; norm_num [trade]
    rw [hh] at ha
    exact Eventually.of_forall fun _ => ha.trans_le (div_nonneg (setDist_nonneg _ _) (Real.sqrt_nonneg _))
  apply by_ultra
  intro U hU
  have hu := s.restrict hU
  obtain ⟨v,hn,hv⟩ := direction_limit hu (ht.mono_left hU)
  obtain ⟨hx,hp,he⟩ := constraints hu h hn hv
  have hh : a < 1-Real.sqrt v.p02 :=
    ha.trans_le (sub_le_sub_left (Real.sqrt_le_sqrt he) _)
  have hc : ContinuousAt (fun c => (1-Real.sqrt v.p02)/length 1 c) 0 := by
    unfold length
    fun_prop (disch := norm_num)
  have hj := hc.eventually (lt_mem_nhds
    (show a < (1-Real.sqrt v.p02)/length 1 0 by simpa [length] using hh))
  obtain ⟨c,hc',ha'⟩ := ((eventually_mem_set.mpr
    (self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0))).and (hj.filter_mono nhdsWithin_le_nhds)).exists
  exact hu.oblique hc' hx hp hv a ha'

theorem lower_bounds (s : Family F D Y Γ) :
    ((1/Real.sqrt 2:ℝ) : EReal) ≤ liminf (fun i => (↑(coeffDist (D i) (Y i)/D i) : EReal)) F ∧
    (1:EReal) ≤ liminf (fun i => (↑(setDist (D i) (Γ i)/D i) : EReal)) F ∧
    ∀ r ∈ Icc (1/Real.sqrt 2) 1,
      Tendsto (fun i => coeffDist (D i) (Y i)/D i) F (𝓝 r) →
      (trade r : EReal) ≤ liminf (fun i => (↑(setDist (D i) (Γ i)/Real.sqrt (D i)) : EReal)) F :=
  ⟨s.coeff_lower.liminf,by simpa using s.metric_lower.liminf,
    fun _ hr ht => (s.trade_lower hr.2 ht).liminf⟩

end CrossZero.Distance
