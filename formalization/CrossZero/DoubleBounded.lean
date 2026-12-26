module

public import CrossZero.DoubleWhole
public import CrossZero.PoleRule

@[expose] public section

/-! The unrestricted turn orientation at the double angular
root, first in each coefficient regime separately. -/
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

theorem double_drift (N : ℕ) : ∀ᶠ i in F, (P i).root (u i) →
    |(P i).δ| ≤ (h i)^N * (P i).phaseDefect := by
  obtain ⟨S,hS,hh⟩ := Double.whole (σ := .drift) s trivial N
  filter_upwards [hh (S/2) ⟨half_pos hS,half_lt_self hS⟩] with i hi hz
  exact (hi hz.2.1).2.2.1 hz.2.2

lemma double_cut (hv : ∀ᶠ i in F, (P i).passes (u i)) :
    ∃ t > 0, ∀ᶠ i in F, (P i).passes (cut h t i) := by
  obtain ⟨S,hS,hh⟩ := Double.whole (σ := .drift) s trivial 0
  refine ⟨S/2,half_pos hS,?_⟩
  filter_upwards [hh (S/2) ⟨half_pos hS,half_lt_self hS⟩,hv] with i hi hp
  exact (hi hp).2.1.passes

lemma double_outer (q : FarScale F P h L β) (hv : ∀ᶠ i in F, (P i).passes (u i)) :
    ∀ᶠ i in F, (P i).D 1 (u i) = 0 → (P i).directed (u i) := by
  obtain ⟨S,hS,hh⟩ := Double.whole (σ := .outer) s ⟨L,β,q⟩ 0
  filter_upwards [hh (S/2) ⟨half_pos hS,half_lt_self hS⟩,hv] with i hi hp
  exact Peak.Prefix.directed (hi hp).2.2.2

theorem double_bounded [NeBot F]
    (hb : Tendsto (fun i => (P i).b/h i) F (𝓝 β))
    (hg : Tendsto (fun i => (P i).B/(h i)^2) F (𝓝 γ))
    (hv : ∀ᶠ i in F, (P i).passes (u i)) (hα : ∀ᶠ i in F, 0 ≤ (P i).α)
    (hd : ∀ᶠ i in F, 0 < (P i).phaseDefect ∧ |(P i).δ| ≤ (P i).phaseDefect) :
    ∀ᶠ i in F, (P i).D 1 (u i) = 0 → (P i).directed (u i) := by
  obtain ⟨S,hS,hh⟩ := Double.whole (σ := .finite) s ⟨β,γ,hb,hg,hd⟩ 0
  have hi (t) (ht : t ∈ Ioo (0:ℝ) S) : ∀ᶠ i in F, (P i).passes (cut h t i) := by
    filter_upwards [hh t ht,hv] with i hi hp
    exact (hi hp).2.1.passes
  let t := S/2
  have ht : t ∈ Ioo (0:ℝ) S := ⟨half_pos hS,half_lt_self hS⟩
  have ht' : t/2 ∈ Ioo (0:ℝ) S := ⟨half_pos ht.1,(half_lt_self ht.1).trans ht.2⟩
  have hc := (s.finite_cut (Equator.regular ht.1)).general_cut
    (s.finite_cut (Equator.regular ht'.1)) (one_div_lt_one_div_of_lt
      ht'.1 (half_lt_self ht.1)) hb hg (hi t ht) (hi _ ht') hα hd
  filter_upwards [hc,hh t ht,hv] with i hg hh hp
  exact Peak.Prefix.directed ((hh hp).2.2.2 hg)

end Escape
end CrossZero.UpperArc
