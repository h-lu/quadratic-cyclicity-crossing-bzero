module

public import CrossZero.CuspCycle

@[expose] public section

/-! Exact statement of Theorem 21 and the reduction to the three
remaining analytic and counting assertions. -/
noncomputable section
open Set Filter Topology
namespace CrossZero
open Cusp Mixed

def Theorem21 : Prop :=
  ∃ ε > 0, ∃ M ≥ (256:ℝ), ∃ g : Space → Space, Approaches g ∧
    ∀ᶠ x in 𝓝 (0:Space), bound x.1 x.2.1 x.2.2 = 3 →
      InRange ε M x (g x) ∧ (∀ y, InRange ε M x y → y = g x) ∧
        AnalyticAt ℝ g x ∧ Cycle x (g x)

theorem Cusp.assemble (hr : RankedHigh) (he : ClosedHigh) (ha : AnchorCount) :
    Theorem21 := by
  obtain ⟨⟨ε,M⟩,c,h⟩ := ((cutoff_near hr he).and ha).exists
  refine ⟨ε,c.small,M,c.large,selection ε M,c.approaches h,?_⟩
  filter_upwards [c.both h,c.analytic h,c.data] with x hu hv hd hn
  have h₀ := (hu hn).chosen
  exact ⟨h₀,fun _ hy => ExistsUnique.unique (hu hn) hy h₀,hv hn,
    (hd hn _ h₀).cycle c.large h₀⟩

end CrossZero
