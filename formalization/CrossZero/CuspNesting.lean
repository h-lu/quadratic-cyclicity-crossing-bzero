module

public import CrossZero.CuspRanked

@[expose] public section

/-! A limit of solutions is taken first at each fixed base and only
then towards the origin. The inverse height remains a coordinate. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Cusp
open Horizontal UpperArc Realization
variable {K : Set BasePoint} {N n : ℕ} {b : Chart K (n+1)} {W : Weight b (N+1)}
  {p : Settings} {c a k v r θ t y l : ℝ} {z : Zoom} {x : Foot}
  {ι : Type*} {F : Filter ι} {Z : ι → Zoom} {T : ι → ℝ}

abbrev Record := Params × ℝ
def level (w : Record) := w.2⁻¹
def Retained (w : Record) := 0 < w.2 ∧ Triple w.1 (level w)

variable {U : Ultrafilter Record} {V : Record → Ultrafilter Record}

lemma nested {S : Record → Prop} :
    (∀ᶠ i in (U.bind V : Filter Record), S i) ↔
      (∀ᶠ i in (U : Filter Record), ∀ᶠ j in (V i : Filter Record), S j) := Iff.rfl

lemma nested_limit {X : Type} [MetricSpace X] [ProperSpace X] [Nonempty X]
    {x : X} {A : Record → X} (ha : Tendsto A (U.bind V : Filter Record) (𝓝 x)) :
    ∃ a : Record → X, Tendsto a (U : Filter Record) (𝓝 x) ∧
      ∀ᶠ i in (U : Filter Record), Tendsto A (V i : Filter Record) (𝓝 (a i)) := by
  let a (i : Record) := Classical.epsilon (fun z => Tendsto A (V i : Filter Record) (𝓝 z))
  have hh : ∀ᶠ i in (U : Filter Record), Tendsto A (V i : Filter Record) (𝓝 (a i)) := by
    have hb : ∀ᶠ i in (U.bind V : Filter Record), A i ∈ Metric.closedBall x 1 :=
      ha.eventually (eventually_mem_set.mpr (Metric.closedBall_mem_nhds x one_pos))
    filter_upwards [nested.mp hb] with i hi
    obtain ⟨y,_,hy⟩ := ultra_limit (isCompact_closedBall ..) hi
    exact Classical.epsilon_spec (show ∃ z, Tendsto A (V i : Filter Record) (𝓝 z) from ⟨y,hy⟩)
  refine ⟨a,?_,hh⟩
  intro s hs
  obtain ⟨t,ht,hc,hsub⟩ := exists_mem_nhds_isClosed_subset hs
  have hu : ∀ᶠ i in (U.bind V : Filter Record), A i ∈ t := ha.eventually (eventually_mem_set.mpr ht)
  change ∀ᶠ i in (U : Filter Record), a i ∈ s
  filter_upwards [hh,nested.mp hu] with i hi hj
  exact hsub (hc.mem_of_tendsto hi hj)

structure Nest (U : Ultrafilter Record) (V : Record → Ultrafilter Record) : Prop where
  tend : ↑U ≤ 𝓝 (0:Record)
  row : ∀ᶠ w in (U : Filter Record), Row w.1
  fiber : ∀ᶠ w in (U : Filter Record), (V w : Filter Record) ≤ 𝓝 w
  support : ∀ᶠ w in (U.bind V : Filter Record), w ∈ records

lemma nest_of_closure (hu : ↑U ≤ 𝓝 (0:Record))
    (he : ∀ᶠ w in (U : Filter Record), Row w.1 ∧ w ∈ closure records) :
    ∃ V, Nest U V := by
  let V (w : Record) := Classical.epsilon
    (fun v : Ultrafilter Record => records ∈ v ∧ ↑v ≤ 𝓝 w)
  have hc : ∀ᶠ w in (U : Filter Record), records ∈ V w ∧ ↑(V w) ≤ 𝓝 w :=
    he.mono fun _ hi => Classical.epsilon_spec (mem_closure_iff_ultrafilter.mp hi.2)
  exact ⟨V,hu,he.mono fun _ hi => hi.1,hc.mono fun _ hi => hi.2,
    nested.mpr (hc.mono fun _ hi => hi.1)⟩

namespace Nest
variable (s : Nest U V)
include s

lemma both : ↑(U.bind V) ≤ 𝓝 (0:Record) := by
  intro S hS
  apply (nested (U := U) (V := V) (S := fun i => i ∈ S)).mpr
  filter_upwards [s.fiber,s.tend (eventually_eventually_nhds.mpr hS)] with i hi hs
  exact hi hs

lemma batch : Batch (U.bind V : Filter Record) Prod.fst level := by
  have ht := tendsto_id.mono_left s.both
  exact ⟨ht.fst_nhds,tendsto_inv_nhdsGT_zero.comp
    (tendsto_nhdsWithin_iff.mpr ⟨ht.snd_nhds,s.support.mono fun _ hi => hi.2.1⟩),
    s.support.mono fun _ hi => hi.1,s.support.mono fun _ hi => hi.2.2⟩

end Nest
end CrossZero.Cusp
