module

public import CrossZero.CutStop

@[expose] public section

/-! The signed cut rule at scale K=-1 with bounded slow data,
provided there is a further actual turn at another interior height. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.UpperArc
open Horizontal
variable {a k T T' b g β : ℝ} {ι : Type*} {F : Filter ι} {p : ι → Params}
    {h u u' L : ι → ℝ}

namespace Finite
variable [NeBot F] (s : Finite F p h u a (-1) T)
include s

theorem bounded_cut (s' : Finite F p h u' a (-1) T') (hT : T < T')
    (hb : Tendsto (fun i => (p i).b/h i) F (𝓝 b))
    (hg : Tendsto (fun i => (p i).B/(h i)^2) F (𝓝 g))
    (hv : ∀ᶠ i in F, (p i).passes (u i)) (hv' : ∀ᶠ i in F, (p i).passes (u' i))
    (ha : ∀ᶠ i in F, 0 < (p i).α)
    (hd : ∀ᶠ i in F, 0 < (p i).phaseDefect ∧ |(p i).δ| ≤ (p i).phaseDefect) :
    ∀ᶠ i in F, Peak.Prefix ((p i).D 1) (p i).signedPhase (u i) := by
  have ha' : 0 ≤ a := ge_of_tendsto s.tilt (by
    filter_upwards [ha,s.pos] with i hi hh
    exact (div_pos hi hh).le)
  rcases s.cut_cases s' hT hb hg hv' with ho|⟨hB,hG⟩|⟨hG,ho,hz⟩
  · filter_upwards [s.ordinary_cut hb hg ho,hd] with i hi hh
    exact hi.2 hh.1 hh.2
  · filter_upwards [s.left_cut hb hg hv ha' hB hG,s.sign_at_cut hg hG,ha] with i hi h hα
    exact Peak.Prefix.of_neg (h hα) hi
  filter_upwards [s.right_cut hb hg hv ho hz,s.sign_at_cut hg hG,ha] with i hi h hα
  exact Peak.Prefix.of_pos (h hα) hi

end Finite
end CrossZero.UpperArc
