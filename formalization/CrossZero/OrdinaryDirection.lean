module

public import CrossZero.OrdinaryCoordinates

@[expose] public section

/-! Physical orientation of every ordinary zero in a bounded
finite interior scale. The filter and the scale at each height
are arbitrary. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.UpperArc
open Center Horizontal
variable {a k T b g : ℝ}

lemma ordinary_bounded_iff (h : Regular k T) :
    BothOrd (bounded a k b g) T ↔
      (∀ y ≥ foot a k T, 0 < y^2-b*y+g) ∧
      (∀ y ≥ foot (-a) k T, 0 < y^2+b*y+g) := by
  simp only [BothOrd,OrdinaryAt,ordinary_iff,Settings.flip_m,Settings.flip_δ,Settings.flip_a,
    Settings.flip_k,quadratic,Settings.flip_b,Settings.flip_g]
  simp [bounded,Settings.a,Settings.k,Settings.b,Settings.m,Settings.g,Settings.δ,h.foot_pos]

namespace Finite
variable {ι : Type*} {F : Filter ι} {p : ι → Params} {h u : ι → ℝ}
    (s : Finite F p h u a k T)
include s

theorem ordinary (hb : Tendsto (fun i => (p i).b/h i) F (𝓝 b))
    (hg : Tendsto (fun i => (p i).B/(h i)^2) F (𝓝 g)) (ho : BothOrd (bounded a k b g) T) :
    ∀ᶠ i in F, (p i).openTurn (u i) ∧
      (0 < (p i).phaseDefect → |(p i).δ| ≤ (p i).phaseDefect →
       (p i).D 1 (u i) = 0 → (p i).directed (u i)) := by
  obtain ⟨M,hM,B,w,he⟩ := pair a s.regular 4 0
  obtain ⟨c,hc⟩ := he.exists
  obtain ⟨v,⟨f⟩,⟨r⟩⟩ := hc.exists
  have hpos := f.exit.scale
  rw [← bounded_profile] at ho
  have ht := (decode_limit c a k T b g).comp (s.full_chart c hb hg)
  filter_upwards [ht.eventually (ordinary_direction hM ho f r),s.pos] with i hi hp
  have hz := hi (div_pos hp hpos)
  simp only [Function.comp_apply,chartZ_decode c (z := fullZoom c (h i) (p i) (u i)) rfl,fullZoom_field hpos hp,
    fullZoom_height hpos hp] at hz
  exact hz

theorem ordinary_sign (hb : Tendsto (fun i => (p i).b/h i) F (𝓝 b))
    (hg : Tendsto (fun i => (p i).B/(h i)^2) F (𝓝 g))
    (hl : ∀ y ≥ foot a k T, 0 < y^2-b*y+g)
    (hr : ∀ y ≥ foot (-a) k T, 0 < y^2+b*y+g) :
    ∀ᶠ i in F, (p i).openTurn (u i) ∧
      (0 ≤ (p i).α → 0 < (p i).phaseDefect → |(p i).δ| ≤ (p i).phaseDefect →
       (p i).D 1 (u i) = 0 → 0 < (p i).α ∧ (p i).B ≠ Bstar (p i).k ∧
        ((p i).B-Bstar (p i).k)*deriv ((p i).D 1) (u i) < 0) := by
  filter_upwards [s.ordinary hb hg ((ordinary_bounded_iff s.regular).mpr ⟨hl,hr⟩)] with i hi
  exact ⟨hi.1,fun ha hp hd hz => (hi.2 hp hd hz).sign ha⟩

end Finite
end CrossZero.UpperArc
