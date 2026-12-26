module

public import CrossZero.ProjectedPair

@[expose] public section

/-! The remaining existence problem concerns only the two open
three-cycle rows, even for sequences meeting several strata. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.Mixed

def Triple : Prop :=
  ∀ ε > 0, ∀ᶠ x : Space in 𝓝 0, bound x.1 x.2.1 x.2.2 = 3 →
    ∃ b δ : ℝ, |b| < ε ∧ |δ| < ε ∧ Realizes (chosen x b δ).field H 3 ε

theorem projectionSharp_iff_three : ProjectionSharp ↔ Triple := by
  constructor
  · intro hh ε hε
    refine eventually_iff_seq_eventually.mpr ?_
    intro x hx
    obtain ⟨b,δ,hb,hd,he⟩ := hh _ _ _ hx.fst_nhds hx.snd_nhds.fst_nhds hx.snd_nhds.snd_nhds
    filter_upwards [he ε hε,Metric.tendsto_nhds.mp hb ε hε,
      Metric.tendsto_nhds.mp hd ε hε] with j hj hjb hjd hn
    rw [Real.dist_eq,sub_zero] at hjb hjd
    exact ⟨b j,δ j,hjb,hjd,by rw [← hn]; exact hj⟩
  intro h B k α hB hk ha
  let x : ℕ → Space := fun j => (B j,k j,α j)
  have ht : Tendsto x atTop (𝓝 0) := hB.prodMk_nhds (hk.prodMk_nhds ha)
  refine along (x := x) (m := fun x => bound x.1 x.2.1 x.2.2) ?_
  intro ε hε
  filter_upwards [ht.eventually (pair_reaches hε),ht.eventually (h ε hε)] with j hp hh
  have he := bound_le_three (x j).1 (x j).2.1 (x j).2.2
  rcases he.eq_or_lt with hz|hz
  · simp only [reaches,hz]
    exact hh hz
  have hm : capTwo (x j) = bound (x j).1 (x j).2.1 (x j).2.2 :=
    min_eq_right (by omega)
  simpa only [reaches,hm] using hp

theorem theorem2_iff_three : Theorem2 ↔ Params.HighBound ∧ Triple :=
  and_congr Params.projectionUpper_iff projectionSharp_iff_three

end CrossZero.Mixed
