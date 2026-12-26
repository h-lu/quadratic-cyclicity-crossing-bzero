module

public import CrossZero.EquatorOuterStop
public import CrossZero.EquatorComparable
public import CrossZero.FiniteOrientation

@[expose] public section

/-! The whole nonsingular positive-force equator. No lower scale
ratios are specified by the caller. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc
open Horizontal
variable {ι : Type*} {F : Filter ι} {P : ι → Params} {h u L : ι → ℝ}
    {a k T c v M m β γ : ℝ} {Z : ι → Zoom}
variable {ρ : ι → ℝ} {j r : ℝ}

open Peak (atTime family untwist tiltOf)
open Equator (ray)
namespace Escape

lemma restrict {G : Filter ι} (s : Escape F P h u a k) (hG : G ≤ F) :
    Escape G P h u a k :=
  ⟨s.field.mono_left hG,s.small.mono_left hG,s.pos.filter_mono hG,s.tilt.mono_left hG,
    s.force.mono_left hG,s.height.mono_left hG⟩

variable (s : Escape F P h u a 1)
include s

theorem equator_dominant [NeBot F] (q : FarScale F P h L β) (ha : |a| < 2)
    (hp : ∀ᶠ i in F, (P i).b/L i ≠ 0)
    (hr : Tendsto (fun i => (P i).α/h i/((P i).b/L i)) F (𝓝 0))
    (hd : ∀ᶠ i in F, |(P i).δ| ≤ (P i).phaseDefect)
    (hv : ∀ᶠ i in F, (P i).passes (u i)) :
    ∀ᶠ i in F, (P i).D 1 (u i) ≠ 0 := by
  obtain ⟨M,hM,b,w,he⟩ := Equator.pair ha 0
  obtain ⟨c,hslow,hc⟩ := he.exists
  obtain ⟨v,f,g,hm⟩ := hc.exists
  let ρ (i : ι) := (P i).b/L i
  have h₀ : a = 0 := by
    have h₁ := hr.mul q.slow
    rw [zero_mul] at h₁
    exact tendsto_nhds_unique s.tilt (h₁.congr' (hp.mono fun _ hi => div_mul_cancel₀ _ hi))
  have hβ : Tendsto (fun i => (P i).b/L i/ρ i) F (𝓝 1) :=
    tendsto_const_nhds.congr' (hp.mono fun _ hi => (div_self hi).symm)
  have hl := s.end_laws f.station.exit.scale q
  have hz : Tendsto (endZ c L h P u) F (𝓝 (ray a β)) := s.end_lim c q
  have ho : ∀ᶠ i in F, Equator.Outer c (endZ c L h P u i) := by
    filter_upwards [hl,hv,s.equator_opens ha] with i hi hh ht
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hi
    refine ⟨⟨h₁,h₂,h₄,h₃⟩,?_⟩
    rw [h₅,h₆]
    exact ht.mp hh
  have hn := Equator.outer_exclude f g (hm h₀) hM h₀ hslow hz (s.end_ray q c hr hβ hd)
    q.slow hp (s.drift_ratio q.small q.pos hr hβ hd) ho
  filter_upwards [hn,hl] with i hi hh he
  obtain ⟨_,_,_,_,h₁,h₂⟩ := hh
  apply hi
  rw [Equator.measure,h₁,h₂,Params.D_factor,he,mul_zero]

theorem equator_direction (ha : |a| < 2) (hv : ∀ᶠ i in F, (P i).passes (u i))
    (hα : ∀ᶠ i in F, 0 ≤ (P i).α)
    (hd : ∀ᶠ i in F, 0 < (P i).phaseDefect ∧ |(P i).δ| ≤ (P i).phaseDefect) :
    ∀ᶠ i in F, (P i).D 1 (u i) = 0 → (P i).directed (u i) := by
  have hB : Tendsto (fun i => (P i).B) F (𝓝 0) := s.field.fst_nhds
  have hb : Tendsto (fun i => (P i).b) F (𝓝 0) := s.field.snd_nhds.snd_nhds.snd_nhds.fst_nhds
  obtain ⟨t,ht,hpass⟩ := s.inside_cuts ha hv
  have hf := s.finite_cut (Equator.regular ht)
  apply by_ultra
  intro V hV
  have z := s.restrict hV
  obtain ⟨L,m,β,γ,q⟩ := Scale.select (U := V) z.small (hb.mono_left hV) (hB.mono_left hV) z.pos
  have hd' := hd.filter_mono hV
  have hv' := hv.filter_mono hV
  rcases q.nonneg.eq_or_lt with hm|hm
  · have hg := (hf.restrict hV).dominant_pos q hm.symm
      ((hpass t (right_mem_Ioc.mpr ht)).filter_mono hV)
    obtain ⟨h₁,h₂,h₃,h₄⟩ := q.refine_second hm.symm hg
    have h₅ := h₂.mono fun _ hi => hi.1
    have h₆ := hd'.mono fun _ hi => hi.2
    rcases Peak.physical_ratio z.pos h₅ (hα.filter_mono hV) (hd'.mono fun _ hi => hi.1) with
      ⟨hp,_,hr⟩|⟨hp,hr⟩
    · exact (z.equator_comparable ⟨h₁,h₂,h₃,h₄⟩ ha hp hr h₆ hv').mono fun _ hi _ => hi
    exact (z.equator_dominant ⟨h₁,h₂,h₃,h₄⟩ ha hp hr h₆ hv').mono fun _ hi he => (hi he).elim
  obtain ⟨h₁,h₂⟩ := q.positive hm
  exact z.equator_bounded ha h₁ h₂ hv' (hα.filter_mono hV) hd'

end Escape
end CrossZero.UpperArc
