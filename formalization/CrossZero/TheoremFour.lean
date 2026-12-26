module

public import CrossZero.DistanceLimits

@[expose] public section

attribute [local instance 2000] CrossZero.QuadField.toEuclid._proof_2

/-! Theorem 4. The lower limits also allow infinite ratios. For the
upper estimates the fields are indexed by every sufficiently small
positive D, and the same three hyperbolic cycles give both limits. -/
noncomputable section
open Set Filter Topology Metric
namespace CrossZero

namespace Distance

def Attains (r : ℝ) : Prop :=
  ∃ (Y : ℝ → QuadField) (Γ : ℝ → Fin 3 → Orbit),
    Family (𝓝[>] 0) id Y Γ ∧
    (∀ᶠ d : ℝ in 𝓝[>] 0, ∀ j, IsHyperbolic (Y d) (Γ d j)) ∧
    Tendsto (fun d => coeffDist d (Y d)/d) (𝓝[>] 0) (𝓝 r) ∧
    Tendsto (fun d => setDist d (Γ d)/Real.sqrt d) (𝓝[>] 0) (𝓝 (trade r)) ∧
    (r = 1 → Tendsto (fun d => setDist d (Γ d)/d) (𝓝[>] 0) (𝓝 1))

theorem attain (r : ℝ) (hr : r ∈ Icc (1/Real.sqrt 2) 1) : Attains r := by
  obtain ⟨Y,Γ,hs⟩ := select hr
  have he := sample_ratio hs
  have h := sample_family hs
  refine ⟨Y,Γ,h,hs.mono (fun _ hd j => (hd.2.1 j).2),he,?_,?_⟩
  · refine (h.trade_lower hr.2 he).squeeze (bound_trade (budget_data hr).1.1) ?_
    filter_upwards [hs] with d hd
    exact div_le_div_of_nonneg_right hd.2.2.2 (Real.sqrt_nonneg _)
  rintro rfl
  refine h.metric_lower.squeeze bound_linear ?_
  filter_upwards [self_mem_nhdsWithin,hs] with d hd hd'
  exact div_le_div_of_nonneg_right hd'.2.2.2 (le_of_lt hd)

end Distance

open Distance

def Theorem4.{u} : Prop :=
  (∀ {ι : Type u} {F : Filter ι} {D : ι → ℝ} {Y : ι → QuadField} {Γ : ι → Fin 3 → Orbit},
    Family F D Y Γ →
    ((1/Real.sqrt 2:ℝ) : EReal) ≤ liminf (fun i => (↑(coeffDist (D i) (Y i)/D i) : EReal)) F ∧
    (1:EReal) ≤ liminf (fun i => (↑(setDist (D i) (Γ i)/D i) : EReal)) F ∧
    ∀ r ∈ Icc (1/Real.sqrt 2) 1,
      Tendsto (fun i => coeffDist (D i) (Y i)/D i) F (𝓝 r) →
      (trade r : EReal) ≤ liminf (fun i => (↑(setDist (D i) (Γ i)/Real.sqrt (D i)) : EReal)) F) ∧
  (∀ r ∈ Icc (1/Real.sqrt 2) 1, Attains r)

theorem theorem4 : Theorem4 := ⟨fun h => lower_bounds h,attain⟩

end CrossZero
