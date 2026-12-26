module

public import CrossZero.AnchorCapture

@[expose] public section

/-! The unique triple cycle in every three-cycle slice. The reference
count, properness and rank statements all use the same physical jet. -/
noncomputable section
open Set Filter Topology
namespace CrossZero
namespace Cusp
open Horizontal UpperArc UpperArc.Peak Anchor

lemma reference {ε M : ℝ} (r : Cutoffs ε M) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), Unique ε M (anchor h) := by
  obtain ⟨B₀,hB,b,w,he⟩ := pair 1 0
  obtain ⟨c,hc,hs⟩ := (he.and ((b.slow (isCompact_closedBall _ _)).filter_mono
    nhdsWithin_le_nhds)).exists
  obtain ⟨J,hj⟩ := hc.exists
  obtain ⟨v,f,g,_⟩ := hj.exists
  obtain ⟨σ,a⟩ := graph f g
  obtain ⟨l,u,q⟩ := bracket
  obtain ⟨n,hn⟩ := exists_nat_gt (powerAt f)
  filter_upwards [rectangle a hB q hn r.small M,Anchor.capture r a hB hs q hn] with h hr hi
  exact hr.unique hi

theorem anchor_count : AnchorCount :=
  (cutoff_near ranked_high closed_high).mono fun _ hr => reference hr

end Cusp

theorem theorem21 : Theorem21 :=
  Cusp.assemble Cusp.ranked_high Cusp.closed_high Cusp.anchor_count

end CrossZero
