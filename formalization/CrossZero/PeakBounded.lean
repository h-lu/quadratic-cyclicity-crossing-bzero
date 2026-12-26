module

public import CrossZero.PeakNormalized

@[expose] public section

/-! The finite saddle comparison with bounded slow data in the
comparable branch. All hypotheses now refer to physical parameters. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.UpperArc.Peak
open Horizontal Saddle
variable {a c v M : ℝ} {J N : ℕ}
  {b : Chart (outer M) (8+1)} {w : Weight b (N+1)}
variable {ι : Type*} {F : Filter ι} {P : ι → Params} {h u x L : ι → ℝ}
  {Z : ι → Zoom} {ρ : ι → ℝ} {p : Settings} {j r : ℝ}
  {f : Shot w c v a J} {g : Shot w c v (-a) J}

variable {β γ B : ℝ}

namespace Limit
variable [NeBot F] (s : Limit F P h u a)
include s

theorem bounded_comparable_full
    (hb : Tendsto (fun i => (P i).b/h i) F (𝓝 β))
    (hg : Tendsto (fun i => (P i).B/(h i)^2) F (𝓝 γ))
    (ha : ∀ᶠ i in F, 0 < (P i).α)
    (hβ : Tendsto (fun i => (P i).b/h i/tiltOf P h i) F (𝓝 B))
    (hd : ∀ᶠ i in F, 0 < (P i).phaseDefect ∧ |(P i).δ| ≤ (P i).phaseDefect)
    (hu : ∀ᶠ i in F, (P i).regular (u i) ∧ (P i).passes (u i))
    (hx : Tendsto (fun i => (h i)^2*x i) F (𝓝 1)) :
    ∀ᶠ i in F, x i ≤ u i → (P i).D 1 (x i) = 0 →
      Classified ((P i).D 1) (P i).signedPhase (u i) (x i) := by
  obtain ⟨_,_,_,_,he⟩ := pair a 0
  obtain ⟨c,hc⟩ := he.exists
  obtain ⟨_,hj⟩ := hc.exists
  obtain ⟨_,f,g,hm⟩ := hj.exists
  have hh : Tendsto (fun i => h i/h i) F (𝓝 1) :=
    tendsto_const_nhds.congr' (s.pos.mono fun _ hi => (div_self hi.ne').symm)
  have hr := s.norm_ratios c s.small s.pos hh hb hg ha hβ (hd.mono fun _ hi => hi.2)
  obtain ⟨X,hX,hZ,hδ⟩ := s.centered f.exit.scale hb hg ha hd
  have h₀ := hr.from_bounded ((hX.mixedControl hm).congr hZ)
  have hp : ∀ᶠ i in F, Polar (P i).signedPhase (f.endpoint (family c h h P i))
      (g.endpoint (revZ (family c h h P i))) := by
    filter_upwards [hX.polar f g,hZ,hδ] with i hi he' ⟨d,hd',hδ'⟩
    rw [← he',hδ']
    exact ⟨fun hl hr => mul_pos hd' (hi.1 hl hr),
      fun hl hr => mul_neg_of_pos_of_neg hd' (hi.2 hl hr)⟩
  have hcut : CutRule F P h a := by
    intro v v' T T' h₁ h₂ ht hv hv'
    exact h₁.bounded_cut h₂ ht hb hg hv hv' ha hd
  exact comparable_full s (represents f.exit.scale s.pos) hr one_pos hm h₀ hp hcut hu hx

theorem bounded_comparable
    (hb : Tendsto (fun i => (P i).b/h i) F (𝓝 β))
    (hg : Tendsto (fun i => (P i).B/(h i)^2) F (𝓝 γ))
    (ha : ∀ᶠ i in F, 0 < (P i).α)
    (hβ : Tendsto (fun i => (P i).b/h i/tiltOf P h i) F (𝓝 B))
    (hd : ∀ᶠ i in F, 0 < (P i).phaseDefect ∧ |(P i).δ| ≤ (P i).phaseDefect)
    (hu : ∀ᶠ i in F, (P i).regular (u i) ∧ (P i).passes (u i))
    (hx : Tendsto (fun i => (h i)^2*x i) F (𝓝 1)) :
    ∀ᶠ i in F, x i ≤ u i → (P i).D 1 (x i) = 0 →
      CriticalLast ((P i).D 1) (P i).signedPhase (u i) (x i) := by
  filter_upwards [s.bounded_comparable_full hb hg ha hβ hd hu hx] with i hi hq hzero
  exact (hi hq hzero).1

end Limit
end CrossZero.UpperArc.Peak
