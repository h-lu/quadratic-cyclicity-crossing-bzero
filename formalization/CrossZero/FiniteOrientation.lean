module

public import CrossZero.JointScale
public import CrossZero.BoundedDirection

@[expose] public section

/-! Orientation at an arbitrary finite interior scale with no
assumption on the sizes or limits of b/h and B/h². -/
noncomputable section
open Set Filter Topology
namespace CrossZero.UpperArc.Finite
variable {ι : Type*} {F : Filter ι} {p : ι → Params} {h u : ι → ℝ} {a k T : ℝ}
  (s : Finite F p h u a k T)
include s

theorem directed (hv : ∀ᶠ i in F, (p i).passes (u i) ∧ (p i).D 1 (u i) = 0)
    (ha : ∀ᶠ i in F, 0 ≤ (p i).α)
    (hd : ∀ᶠ i in F, 0 < (p i).phaseDefect ∧ 2*|(p i).δ| ≤ (p i).phaseDefect) :
    ∀ᶠ i in F, (p i).directed (u i) := by
  have hB : Tendsto (fun i => (p i).B) F (𝓝 0) := continuousAt_fst.tendsto.comp s.field
  have hb : Tendsto (fun i => (p i).b) F (𝓝 0) := continuousAt_snd.snd.snd.fst.tendsto.comp s.field
  apply by_ultra
  intro U hU
  have t := s.restrict hU
  obtain ⟨L,m,β,γ,q⟩ := Scale.select (U := U) t.small (hb.mono_left hU) (hB.mono_left hU) t.pos
  have hv' := hv.filter_mono hU
  have hd' := hd.filter_mono hU
  rcases q.nonneg.eq_or_lt with hm|hm
  · have hg := t.dominant_pos q hm.symm (hv'.mono fun _ hi => hi.1)
    obtain ⟨hl,hg',ht,hr⟩ := q.refine_second hm.symm hg
    have hp := hd'.mono fun i hi => And.intro hi.1
      (show |(p i).δ| ≤ (p i).phaseDefect by linarith [hi.2,hi.1])
    exact (t.large_directed hl hg' ht hr hv' hp).mono fun _ hi => hi.2
  obtain ⟨h₁,h₂⟩ := q.positive hm
  exact t.bounded_directed h₁ h₂ hv' (ha.filter_mono hU) hd'

theorem direction :
    ∀ᶠ i in F, (p i).passes (u i) → (p i).D 1 (u i) = 0 →
    0 ≤ (p i).α → 0 < (p i).phaseDefect → 2*|(p i).δ| ≤ (p i).phaseDefect →
      (p i).directed (u i) := by
  by_contra hh
  have hn := not_eventually.mp hh
  push Not at hn
  obtain ⟨U,hU⟩ := exists_ultrafilter_iff.mpr (frequently_iff_neBot.mp hn)
  obtain ⟨hl,hr⟩ := le_inf_iff.mp hU
  have he : ∀ᶠ i in (U : Filter ι), (p i).passes (u i) ∧ (p i).D 1 (u i) = 0 ∧
      0 ≤ (p i).α ∧ 0 < (p i).phaseDefect ∧ 2*|(p i).δ| ≤ (p i).phaseDefect ∧
      ¬ (p i).directed (u i) := le_principal_iff.mp hr
  have ht := (s.restrict hl).directed (he.mono fun _ hi => ⟨hi.1,hi.2.1⟩)
    (he.mono fun _ hi => hi.2.2.1) (he.mono fun _ hi => ⟨hi.2.2.2.1,hi.2.2.2.2.1⟩)
  obtain ⟨_,hi,h⟩ := (he.and ht).exists
  exact hi.2.2.2.2.2 h

end CrossZero.UpperArc.Finite
