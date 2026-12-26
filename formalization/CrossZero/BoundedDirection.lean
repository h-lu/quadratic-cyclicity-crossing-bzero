module

public import CrossZero.TwinDirection
public import CrossZero.PhysicalContact

@[expose] public section

/-! Every bounded finite zero has the prescribed direction, including both stops. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.UpperArc.Finite
variable {ι : Type*} {F : Filter ι} [NeBot F] {p : ι → Params} {h u : ι → ℝ} {a k T b g : ℝ}
  (s : Finite F p h u a k T)
include s

theorem bounded_directed (hb : Tendsto (fun i => (p i).b/h i) F (𝓝 b))
    (hg : Tendsto (fun i => (p i).B/(h i)^2) F (𝓝 g))
    (hv : ∀ᶠ i in F, (p i).passes (u i) ∧ (p i).D 1 (u i) = 0)
    (ha : ∀ᶠ i in F, 0 ≤ (p i).α)
    (hd : ∀ᶠ i in F, 0 < (p i).phaseDefect ∧ 2*|(p i).δ| ≤ (p i).phaseDefect) :
    ∀ᶠ i in F, (p i).directed (u i) := by
  rcases s.bounded_type hb hg hv with ho|ho
  · filter_upwards [s.ordinary hb hg ho,hv,hd] with i hi hh hp
    exact hi.2 hp.1 (by linarith [hp.2,abs_nonneg (p i).δ]) hh.2
  filter_upwards [s.twin_sign hb hg ho,hv,ha,hd] with i hi hh hα hp
  obtain ⟨h₁,h₂,h₃⟩ := hi hh.1 hh.2 hα hp.1 hp.2
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h₁ (sub_neg.mpr h₂)) h₃

end CrossZero.UpperArc.Finite
