module

public import CrossZero.DoubleBounded

@[expose] public section

/-! Uniform double-root control, without restrictions on the
ratio of the two lower coefficients to the high-turn scale. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc
open Horizontal
variable {ι : Type*} {F : Filter ι} {P : ι → Params} {h u L : ι → ℝ}
    {a k T c v M m β γ : ℝ} {Z : ι → Zoom}
open Saddle Double
namespace Escape
variable (s : Escape F P h u 2 1)
include s

theorem double_direction (hv : ∀ᶠ i in F, (P i).passes (u i))
    (hα : ∀ᶠ i in F, 0 ≤ (P i).α)
    (hd : ∀ᶠ i in F, 0 < (P i).phaseDefect ∧ |(P i).δ| ≤ (P i).phaseDefect) :
    ∀ᶠ i in F, (P i).D 1 (u i) = 0 → (P i).directed (u i) := by
  have hB : Tendsto (fun i => (P i).B) F (𝓝 0) := s.field.fst_nhds
  have hb : Tendsto (fun i => (P i).b) F (𝓝 0) := s.field.snd_nhds.snd_nhds.snd_nhds.fst_nhds
  obtain ⟨t,ht,hpass⟩ := s.double_cut hv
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
    exact (z.double_outer ⟨h₁,h₂,h₃,h₄⟩ hv')
  obtain ⟨h₁,h₂⟩ := q.positive hm
  exact z.double_bounded h₁ h₂ hv' (hα.filter_mono hV) hd'

end Escape

lemma Escape.double_rule (s : Escape F P h u 2 1) :
    ∀ᶠ i in F, TurnRule (P i) (u i) := by
  have he : ∀ᶠ i in F, (P i).passes (u i) ∧ 0 ≤ (P i).α ∧ SmallDrift (P i) →
      (P i).D 1 (u i) = 0 → (P i).directed (u i) := by
    apply by_ultra_on
    intro U hU hh
    exact (s.restrict hU).double_direction (hh.mono fun _ hi => hi.1)
      (hh.mono fun _ hi => hi.2.1) (hh.mono fun _ hi => hi.2.2.simple)
  filter_upwards [s.double_drift 1,he,s.small.eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with i hd ho hi
  refine ⟨fun hz => ?_,fun hv ha hh => ho ⟨hv,ha,hh⟩⟩
  have h := hd hz
  rw [pow_one] at h
  have hp : 0 ≤ (P i).phaseDefect := by unfold Params.phaseDefect;positivity
  linarith [mul_le_mul_of_nonneg_right hi.le hp]

theorem Escape.positive_rule (s : Escape F P h u a 1) :
    ∀ᶠ i in F, TurnRule (P i) (u i) := by
  by_cases hd : |a| = 2
  · rcases (abs_eq (by norm_num : (0:ℝ) ≤ 2)).mp hd with h₀|h₀
    · subst a;exact s.double_rule
    have hr : Escape F (rev ∘ P) h u (-a) 1 :=
      ⟨rev_origin.comp s.field,s.small,s.pos,s.tilt.neg.congr'
        (Eventually.of_forall fun i => (neg_div (h i) (P i).α).symm),s.force,s.height⟩
    rw [h₀,neg_neg] at hr
    filter_upwards [hr.double_rule,s.tilt.eventually
      (gt_mem_nhds (show a < 0 by linarith)),s.pos] with i hi hh hp
    exact hi.reflect (by simpa using (div_lt_iff₀ hp).mp hh)
  exact s.simple_rule hd

end CrossZero.UpperArc
