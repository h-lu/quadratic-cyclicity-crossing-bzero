module

public import CrossZero.DoubleRule
public import CrossZero.AwaySharp

@[expose] public section

/-! Projection and sharpness in every fixed positive wedge,
including both double directions, with no restriction on height. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc
open Horizontal
variable {ι : Type*} {F : Filter ι} {P : ι → Params} {h u L : ι → ℝ}
    {a k T c v M m β γ : ℝ} {Z : ι → Zoom}
open Saddle
variable {A Q ε : ℝ} {p : Params} {U : Ultrafilter ι}

theorem Wedge.rule_any (hA : 0 ≤ A) :
    ∀ᶠ z in ((𝓝 (0:Params)) ×ˢ (atTop : Filter ℝ)), Wedge A z.1 → TurnRule z.1 z.2 := by
  apply by_ultra_on
  intro U hU hv
  rcases Wedge.select hA (tendsto_fst.mono_left hU) (tendsto_snd.mono_left hU)
      hv with ⟨_,_,s⟩|⟨_,_,s⟩
  · exact s.rule
  exact s.positive_rule

theorem Wedge.uniform_any (hA : 0 ≤ A) :
    ∃ M : ℝ, 256 ≤ M ∧ ∀ᶠ p in 𝓝 (0:Params), Wedge A p →
      ∀ Q : ℝ, M < Q → TurnRule p Q ∧ TurnRule (rev p) Q := by
  obtain ⟨S,hS,B,hB,hs⟩ := mem_prod_iff.mp (Wedge.rule_any hA)
  obtain ⟨m,hm⟩ := mem_atTop_sets.mp hB
  refine ⟨max 256 m,le_max_left ..,?_⟩
  filter_upwards [hS,rev_origin.eventually (eventually_mem_set.mpr hS)] with p hp hr hw Q hQ
  have hb := hm Q ((le_max_right _ _).trans hQ.le)
  exact ⟨hs (a := (p,Q)) ⟨hp,hb⟩ hw,hs (a := (rev p,Q)) ⟨hr,hb⟩ hw.flip⟩

theorem Wedge.tube_any (hA : 0 ≤ A) :
    ∃ ρ > 0, ∀ᶠ p in 𝓝 (0:Params), Wedge A p →
      N p.field H ρ ≤ regularBound p := by
  obtain ⟨M,hM,hu⟩ := Wedge.uniform_any hA
  refine ⟨captureRadius M,captureRadius_pos (by linarith),?_⟩
  filter_upwards [hu,TurnRule.mass hM,Params.tube_le_high (show 64 ≤ M by linarith)]
    with p hp hm ht hw
  exact ht.trans (hm (hp hw))

theorem Wedge.projection_any (hA : 0 ≤ A) :
    ∃ ρ > 0, ∃ η > 0, ∀ B k α b δ : ℝ,
      Real.sqrt (B^2 + k^2 + α^2 + b^2 + δ^2) < η → 0 ≤ k → |α| ≤ A*Real.sqrt k →
        N (Y B k α b δ) H ρ ≤ bound B k α := by
  obtain ⟨ρ,hρ,h⟩ := Wedge.tube_any hA
  obtain ⟨η,hη,he⟩ := Params.eventually_iff.mp h
  refine ⟨ρ,hρ,η,hη,fun B k α b δ hn hk ha => ?_⟩
  exact (he (B,k,α,b,δ) hn ⟨hk,ha⟩).trans (Nat.cast_le.mpr (regularBound_n _))

theorem Wedge.full (hA : 0 ≤ A) :
    (∃ ρ > 0, ∃ η > 0, ∀ B k α b δ : ℝ,
      Real.sqrt (B^2 + k^2 + α^2 + b^2 + δ^2) < η → 0 ≤ k → |α| ≤ A*Real.sqrt k →
        N (Y B k α b δ) H ρ ≤ bound B k α) ∧
    (∀ B k α : ℕ → ℝ, Tendsto B atTop (𝓝 0) → Tendsto k atTop (𝓝 0) →
      Tendsto α atTop (𝓝 0) → (∀ᶠ j in atTop, 0 ≤ k j ∧ |α j| ≤ A*Real.sqrt (k j)) →
      ∃ b δ : ℕ → ℝ, Tendsto b atTop (𝓝 0) ∧ Tendsto δ atTop (𝓝 0) ∧
        ∀ ε > 0, ∀ᶠ j in atTop, Realizes (Y (B j) (k j) (α j) (b j) (δ j))
          H (bound (B j) (k j) (α j)) ε) :=
  ⟨projection_any hA,fun _ _ _ => sharp_any A⟩

end CrossZero.UpperArc
