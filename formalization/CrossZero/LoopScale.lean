module

public import CrossZero.LoopDiagram

@[expose] public section

/-! Return to the original parameter B and retain a common tube.
The perturbation scale, drift and entire parameter width can be
made smaller than any prescribed positive tolerance. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Transition
open Horizontal UpperArc Saddle
variable {a c h r v t y u g δ s ε ξ Q : ℝ}

namespace Setup
variable {P : Setup} {A η e i j m M ρ : ℝ}

theorem Tube.scenario (b : P.Tube A η s e M ε r δ i j m ρ ξ)
    (hp : ∀ g, |g| ≤ e → P.Prepared r g δ) (hξ : ξ < ρ) :
    let w := (P.c*r)^2
    ∃ L M U D S z, Scenario (sweep (P.c*r) δ) ρ ξ (w*e) (w*i) (w*j) L M U D S z := by
  intro w
  refine ⟨_,_,_,_,b.diagram.scenario (Q := P.height r δ i 0) hξ ?_⟩
  rw [← b.restore ((P.c*r)^2*i),rescale_eq b.positive_factor]
  obtain ⟨S,hh,hc,hb⟩ := b.birth_orbit hp
  exact ⟨S,hh,hc,fun ε he => (rescale_gt b.positive_factor i).eventually (hb ε he)⟩

end Setup

def Realization (ρ ξ h δ e i j : ℝ) :=
  0 < h ∧ h < ξ ∧ 0 < δ ∧ δ < ξ ∧ 0 < e ∧ e < ξ ∧
  ∃ L M U D S z, Scenario (sweep h δ) ρ ξ e i j L M U D S z

theorem realizations :
    ∃ ρ > 0, ∀ ξ ∈ Ioo (0:ℝ) ρ, ∃ h δ e i j, Realization ρ ξ h δ e i j := by
  obtain ⟨P,hl,hj⟩ := outlets
  obtain ⟨A,η,s,e,M,ε,he,hb,_,ht⟩ := P.tubes
  refine ⟨captureRadius 64,captureRadius_pos (by norm_num),fun ξ hξ => ?_⟩
  have h₀ : Tendsto (fun r => P.c*r) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds).const_mul P.c
  have h₁ : Tendsto (fun r => r^2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds).pow 2
  have h₂ : Tendsto (fun r => (P.c*r)^2*e) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (h₀.pow 2).mul_const e
  obtain ⟨r,⟨δ,i,j,m,b⟩,hpre,hc,hd,hw⟩ := ((ht _ hξ.1).and ((Setup.prepared hl hj).and
    ((h₀.eventually (gt_mem_nhds hξ.1)).and ((h₁.eventually (gt_mem_nhds hξ.1)).and
      (h₂.eventually (gt_mem_nhds hξ.1)))))).exists
  exact ⟨P.c*r,δ,_,_,_,mul_pos P.pos b.scale.1,hc,b.chosen.1,b.chosen.2.trans hd,
    mul_pos b.positive_factor he,hw,b.scenario (fun g hg => hpre _ _ (hg.trans hb) b.chosen') hξ.2⟩

end CrossZero.Transition
