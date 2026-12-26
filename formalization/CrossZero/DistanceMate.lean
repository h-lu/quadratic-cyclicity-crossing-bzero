module

public import CrossZero.DistanceParabola

@[expose] public section

/-! A nearest point on the compact finite chain. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Distance

def mate (d : ℝ) (P : PoincareDisc) : PoincareDisc :=
  Classical.choose ((chain_compact d).exists_infDist_eq_dist (chain_nonempty d) P)

lemma mate_mem (d : ℝ) (P : PoincareDisc) : mate d P ∈ chain d :=
  ((chain_compact d).exists_infDist_eq_dist (chain_nonempty d) P).choose_spec.1

lemma mate_dist (d : ℝ) {S : Orbit} {X : QuadField} {z : Plane}
    (hp : IsPeriodicOrbit X S) (hz : z ∈ S) :
    dist (poincareEmbed z) (mate d (poincareEmbed z)) ≤ cycleHausdorffDist S (chain d) := by
  have he := ((chain_compact d).exists_infDist_eq_dist (chain_nonempty d)
    (poincareEmbed z)).choose_spec.2
  have hf := hausdorffEDist_ne_top_of_nonempty_of_bounded (hp.nonempty.image poincareEmbed)
    (chain_nonempty d) ((periodicOrbit_isCompact hp).image continuous_poincareEmbed).isBounded
    (chain_compact d).isBounded
  exact he.symm.trans_le (infDist_le_hausdorffDist_of_mem (mem_image_of_mem _ hz) hf)

lemma chain_limit : Tendsto (fun d => hausdorffDist H (chain d)) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto Neg.neg (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  refine (boundary_tendsto.comp ht).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with d hd
  change 0 < d at hd
  simp [boundary,hd]
  exact hausdorffDist_comm

variable {ι : Type*} {F : Filter ι} {U : Ultrafilter ι} {D : ι → ℝ}
  {Y : ι → QuadField} {Γ : ι → Fin 3 → Orbit} {r : ℝ}
namespace Family
variable (s : Family F D Y Γ)
include s

lemma max_zero : Tendsto (fun i => setDist (D i) (Γ i)) F (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun a ha => Eventually.of_forall fun i => ha.trans_le (setDist_nonneg _ _),fun ε he => ?_⟩
  have h₁ : 0 < ε/3 := by positivity
  filter_upwards [s.near _ h₁,s.cycles,(chain_limit.comp s.right).eventually (gt_mem_nhds h₁)]
    with i hi hh ht
  refine lt_of_le_of_lt (setDist_le (c := ε/3+ε/3) ?_) (by linarith)
  intro j
  have hp := (hh.2 j).1
  have hf := hausdorffEDist_ne_top_of_nonempty_of_bounded (hp.nonempty.image poincareEmbed)
    nonempty_hemicycle ((periodicOrbit_isCompact hp).image continuous_poincareEmbed).isBounded
    isCompact_hemicycle.isBounded
  exact (hausdorffDist_triangle hf).trans (add_le_add (hi j).le ht.le)

lemma paired {w : ι → Plane} (hw : ∀ᶠ i in F, w i ∈ outerOrbit (Y i) (Γ i)) :
    ∀ᶠ i in F, dist (disc (Y i) (w i)) (mate (D i) (disc (Y i) (w i))) ≤
      setDist (D i) (Γ i) := by
  filter_upwards [hw,s.cycles] with i hi hh
  exact (mate_dist _ (hh.2 (outer (Y i) (Γ i))).1 (undo_mem hi)).trans (le_setDist _ _ _)

end Family
end CrossZero.Distance
