module

public import CrossZero.PositiveWedge

@[expose] public section

/-! Uniform high-turn control on all fields of the sector with
strictly subcritical tilt. Reflection is applied once at field level. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc
open Horizontal
variable {ι : Type*} {F : Filter ι} {P : ι → Params} {h u L : ι → ℝ}
    {a k T c v M m β γ : ℝ} {Z : ι → Zoom}
open Saddle
variable {A Q : ℝ} {p : Params} {U : Ultrafilter ι}

def TurnRule (p : Params) (u : ℝ) :=
  (p.root u → 2*|p.δ| ≤ p.phaseDefect) ∧
    (p.passes u → 0 ≤ p.α → SmallDrift p → p.D 1 u = 0 → p.directed u)

lemma TurnRule.both {u : ℝ} (h : TurnRule p u) (h' : TurnRule (rev p) u)
    (hv : p.passes u) (hd : SmallDrift p) (hz : p.D 1 u = 0) : p.directed u := by
  rcases le_total 0 p.α with ha|ha
  · exact h.2 hv ha hd hz
  exact rev_directed.mp (h'.2 (rev_passes hv) (neg_nonneg.mpr ha) hd.flip
    (by rw [rev_D,Pi.neg_apply,hz,neg_zero]))

lemma Finite.rule {U : Filter ι} (s : Finite U P h u a k T) :
    ∀ᶠ i in U, TurnRule (P i) (u i) := by
  filter_upwards [s.drift 1,s.direction,s.small.eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with i hd ho hi
  refine ⟨fun hz => ?_,fun hv ha hh hz => ho hv hz ha hh.1 hh.2⟩
  have h := hd hz
  rw [pow_one] at h
  have hp : 0 ≤ (P i).phaseDefect := by unfold Params.phaseDefect;positivity
  linarith [mul_le_mul_of_nonneg_right hi.le hp]

lemma Escape.equator_rule (s : Escape F P h u a 1) (ha : |a| < 2) :
    ∀ᶠ i in F, TurnRule (P i) (u i) := by
  have he : ∀ᶠ i in F, (P i).passes (u i) ∧ 0 ≤ (P i).α ∧ SmallDrift (P i) →
      (P i).D 1 (u i) = 0 → (P i).directed (u i) := by
    apply by_ultra_on
    intro U hU hh
    exact (s.restrict hU).equator_direction ha (hh.mono fun _ hi => hi.1)
      (hh.mono fun _ hi => hi.2.1) (hh.mono fun _ hi => hi.2.2.simple)
  filter_upwards [s.equator_drift ha 1,he,s.small.eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with i hd ho hi
  refine ⟨fun hz => ?_,fun hv ha hh => ho ⟨hv,ha,hh⟩⟩
  have h := hd hz
  rw [pow_one] at h
  have hp : 0 ≤ (P i).phaseDefect := by unfold Params.phaseDefect;positivity
  linarith [mul_le_mul_of_nonneg_right hi.le hp]

theorem Wedge.rule (hA : A ∈ Ico (0:ℝ) 2) :
    ∀ᶠ z in ((𝓝 (0:Params)) ×ˢ (atTop : Filter ℝ)), Wedge A z.1 → TurnRule z.1 z.2 := by
  apply by_ultra_on
  intro U hU hv
  rcases Wedge.select hA.1 (tendsto_fst.mono_left hU) (tendsto_snd.mono_left hU) hv with
    ⟨_,_,s⟩|⟨_,ha,s⟩
  · exact s.rule
  exact s.equator_rule (ha.trans_lt hA.2)

theorem Wedge.uniform (hA : A ∈ Ico (0:ℝ) 2) :
    ∃ M : ℝ, 256 ≤ M ∧ ∀ᶠ p in 𝓝 (0:Params), Wedge A p →
      ∀ Q : ℝ, M < Q → TurnRule p Q ∧ TurnRule (rev p) Q := by
  obtain ⟨S,hS,B,hB,hs⟩ := mem_prod_iff.mp (Wedge.rule hA)
  obtain ⟨m,hm⟩ := mem_atTop_sets.mp hB
  refine ⟨max 256 m,le_max_left ..,?_⟩
  filter_upwards [hS,rev_origin.eventually (eventually_mem_set.mpr hS)] with p hp hr hw Q hQ
  have hb := hm Q ((le_max_right _ _).trans hQ.le)
  exact ⟨hs (a := (p,Q)) ⟨hp,hb⟩ hw,hs (a := (rev p,Q)) ⟨hr,hb⟩ hw.flip⟩

end CrossZero.UpperArc
