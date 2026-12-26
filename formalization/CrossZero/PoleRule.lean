module

public import CrossZero.PoleOuter
public import CrossZero.WedgeSharp

@[expose] public section

/-! All simple-root directions, with no restriction on the lower
scale. The reflection is for the original field and both shots. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc
open Horizontal
variable {ι : Type*} {F : Filter ι} {P : ι → Params} {h u L : ι → ℝ}
    {a k T c v M m β γ : ℝ} {Z : ι → Zoom}
open Saddle
namespace Escape
variable (s : Escape F P h u a 1)
include s

theorem pole_direction (ha : 2 < a) (hv : ∀ᶠ i in F, (P i).passes (u i))
    (hα : ∀ᶠ i in F, 0 ≤ (P i).α)
    (hd : ∀ᶠ i in F, 0 < (P i).phaseDefect ∧ |(P i).δ| ≤ (P i).phaseDefect) :
    ∀ᶠ i in F, (P i).D 1 (u i) = 0 → (P i).directed (u i) := by
  have hB : Tendsto (fun i => (P i).B) F (𝓝 0) := s.field.fst_nhds
  have hb : Tendsto (fun i => (P i).b) F (𝓝 0) := s.field.snd_nhds.snd_nhds.snd_nhds.fst_nhds
  obtain ⟨t,ht,hpass⟩ := s.pole_cut ha hv
  have hf := s.finite_cut (Equator.regular ht)
  apply by_ultra
  intro V hV
  have z := s.restrict hV
  obtain ⟨L,m,β,γ,q⟩ := Scale.select (U := V) z.small (hb.mono_left hV) (hB.mono_left hV) z.pos
  have hd' := hd.filter_mono hV
  have hv' := hv.filter_mono hV
  rcases q.nonneg.eq_or_lt with hm|hm
  · have hg := (hf.restrict hV).dominant_pos q hm.symm
      (hpass.filter_mono hV)
    obtain ⟨h₁,h₂,h₃,h₄⟩ := q.refine_second hm.symm hg
    exact (z.pole_outer ⟨h₁,h₂,h₃,h₄⟩ ha hv').mono fun _ hi _ => hi
  obtain ⟨h₁,h₂⟩ := q.positive hm
  exact z.pole_bounded ha h₁ h₂ hv' (hα.filter_mono hV) hd'

end Escape

lemma Escape.pole_rule (s : Escape F P h u a 1) (ha : 2 < a) :
    ∀ᶠ i in F, TurnRule (P i) (u i) := by
  have he : ∀ᶠ i in F, (P i).passes (u i) ∧ 0 ≤ (P i).α ∧ SmallDrift (P i) →
      (P i).D 1 (u i) = 0 → (P i).directed (u i) := by
    apply by_ultra_on
    intro U hU hh
    exact (s.restrict hU).pole_direction ha (hh.mono fun _ hi => hi.1)
      (hh.mono fun _ hi => hi.2.1) (hh.mono fun _ hi => hi.2.2.simple)
  filter_upwards [s.pole_drift ha 1,he,s.small.eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with i hd ho hi
  refine ⟨fun hz => ?_,fun hv ha hh => ho ⟨hv,ha,hh⟩⟩
  have h := hd hz
  rw [pow_one] at h
  have hp : 0 ≤ (P i).phaseDefect := by unfold Params.phaseDefect;positivity
  linarith [mul_le_mul_of_nonneg_right hi.le hp]

lemma TurnRule.reflect {p : Params} {Q : ℝ} (h : TurnRule (rev p) Q) (ha : p.α < 0) :
    TurnRule p Q := by
  refine ⟨fun hz => ?_,fun _ hp => (not_le_of_gt ha hp).elim⟩
  have hr : (rev p).root Q := by
    refine ⟨Peak.regular_rev hz.1,rev_passes hz.2.1,?_⟩
    have he := hz.2.2
    rw [Params.f,FR_eq] at he
    rw [Params.f,FR_eq,rev_rev]
    exact sub_eq_zero.mpr (sub_eq_zero.mp he).symm
  simpa only [rev_phase,show (rev p).δ = -p.δ from rfl,abs_neg] using h.1 hr

lemma Escape.simple_rule (s : Escape F P h u a 1) (ha : |a| ≠ 2) :
    ∀ᶠ i in F, TurnRule (P i) (u i) := by
  rcases ha.lt_or_gt with h'|h'
  · exact s.equator_rule h'
  rcases lt_abs.mp h' with hp|hn
  · exact s.pole_rule hp
  have hr : Escape F (rev ∘ P) h u (-a) 1 :=
    ⟨rev_origin.comp s.field,s.small,s.pos,s.tilt.neg.congr'
      (Eventually.of_forall fun i => (neg_div (h i) (P i).α).symm),s.force,s.height⟩
  filter_upwards [hr.pole_rule (by linarith),s.tilt.eventually (gt_mem_nhds (show a < 0 by linarith)),s.pos]
    with i hi hh hp
  exact hi.reflect (by simpa using (div_lt_iff₀ hp).mp hh)

end CrossZero.UpperArc
