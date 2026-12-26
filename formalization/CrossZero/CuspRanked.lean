module

public import CrossZero.CuspCornerRank

@[expose] public section

/-! Uniform full rank in the original three unknowns throughout the
positive sector. No regularity of a limiting inverse at a stop is assumed. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Cusp

theorem ranked_high : RankedHigh := by
  have ht : ∀ᶠ w in (𝓝 (0:Params) ×ˢ (atTop : Filter ℝ)),
      Realization.Row w.1 ∧ Triple w.1 w.2 → Rank (base w.1) (vars w.1 w.2) := by
    apply by_ultra_on
    intro V hv hh
    have s : Batch (V : Filter (Params × ℝ)) Prod.fst Prod.snd :=
      ⟨tendsto_fst.mono_left hv,tendsto_snd.mono_left hv,
        hh.mono fun _ hi => hi.1,hh.mono fun _ hi => hi.2⟩
    rcases s.select with ⟨_,h⟩|h
    · exact s.rank_peak h
    exact s.rank_corner h
  exact ht.mono fun _ h hr ht => h ⟨hr,ht⟩

theorem full_rank :
    ∀ᶠ w in (𝓝 (0:Params) ×ˢ (atTop : Filter ℝ)),
      Realization.Row w.1 → Triple w.1 w.2 → Nondegenerate (base w.1) (vars w.1 w.2) := by
  obtain ⟨_,_,ho⟩ := oriented_high
  filter_upwards [ranked_high,ho] with w hr hv hw ht
  exact ⟨hr hw ht,(hv hw ht).pos.ne'⟩

end CrossZero.Cusp
