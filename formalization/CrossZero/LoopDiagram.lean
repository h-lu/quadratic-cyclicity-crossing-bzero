module

public import CrossZero.LoopBirth

@[expose] public section

/-! One closed, compact homoclinic loop in the same fixed tube.
The upper saddle prevents this limiting set from being counted. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Transition
open Horizontal UpperArc Saddle
variable {a c h r v t y u g δ s ε ξ Q : ℝ}

open Metric
variable {F : ℝ → Params} {L M U : ℝ → Orbit} {D S : Orbit} {z : Plane} {ρ e i j : ℝ}

structure Scenario (F : ℝ → Params) (ρ ξ e i j : ℝ)
    (L M U : ℝ → Orbit) (D S : Orbit) (z : Plane) : Prop
    extends Diagram F ρ ξ e i j L M U D where
  loop : Homoclinic (F i).field z S
  compact : IsCompact S
  excluded : ¬ IsPeriodicOrbit (F i).field S
  included : InTube H ρ S
  loop_near : cycleHausdorffDist S H ≤ ξ
  birth_limit : Approaches U (𝓝[>] i) S
  birth_both : Converges U (𝓝[>] i) S

lemma Homoclinic.mem {X : QuadField} (h : Homoclinic X z S) : z ∈ S := by
  obtain ⟨_,γ,_,_,_,_,_,_,rfl⟩ := h
  exact mem_insert _ _

lemma Homoclinic.excluded {X : QuadField} (h : Homoclinic X z S) : ¬ IsPeriodicOrbit X S :=
  fun hp => periodicOrbit_eval_ne_zero hp _ h.mem h.1.2.1

lemma Diagram.scenario (d : Diagram F ρ ξ e i j L M U D) (hξ : ξ < ρ)
    (h : Born (F i) Q U (𝓝[>] i)) : ∃ S z, Scenario F ρ ξ e i j L M U D S z := by
  obtain ⟨S,hh,hc,hb⟩ := h
  have hn : S.Nonempty := ⟨_,hh.mem⟩
  have hd : cycleHausdorffDist S H ≤ ξ := by
    by_contra! hlt
    obtain ⟨g,hg,hg'⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT d.order)).and
      (hb _ (sub_pos.mpr hlt))).exists
    have he : |g| ≤ e := abs_le.mpr
      ⟨(d.birth.1.trans hg.1).le,(hg.2.trans d.fold.2).le⟩
    obtain ⟨hp,hi⟩ := (d.exactly _ he _).mpr (Or.inr (Or.inr (Or.inl ⟨hg,rfl⟩)))
    have hf := hausdorffEDist_ne_top_of_nonempty_of_bounded
      (hn.image poincareEmbed) (hp.nonempty.image poincareEmbed)
      (hc.image continuous_poincareEmbed).isBounded
      ((periodicOrbit_isCompact hp).image continuous_poincareEmbed).isBounded
    have ht : cycleHausdorffDist S H ≤ cycleHausdorffDist S (poincareEmbed '' U g) +
        cycleHausdorffDist (U g) H := hausdorffDist_triangle hf
    have hu : Mutual S (U g) (cycleHausdorffDist S H - ξ) := ⟨hg'.2,hg'.1⟩
    linarith [hu.le (sub_pos.mpr hlt),d.near _ he _ hp hi]
  exact ⟨S,_,d,hh,hc,hh.excluded,inTube_of_hausdorffDist_lt nonempty_hemicycle
    isCompact_hemicycle (hn.image _) (hc.image continuous_poincareEmbed)
    (hd.trans_lt hξ),hd,hb.approaches,hb⟩

end CrossZero.Transition
