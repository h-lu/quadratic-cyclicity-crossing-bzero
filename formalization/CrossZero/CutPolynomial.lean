module

public import CrossZero.OrdinaryCut
public import CrossZero.PhysicalContact
public import CrossZero.TwinCut

@[expose] public section

/-! A zero of a limiting quadratic at or beyond the current foot
while there is a later actual passage can only occur with positive
constant term and positive local linear parameter. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.UpperArc
open Horizontal
variable {a k T T' b g β : ℝ} {ι : Type*} {F : Filter ι} {p : ι → Params}
    {h u u' L : ι → ℝ}


lemma stop_after {z : Settings} {r t : ℝ} (hr : 0 < r) (ht : r < t)
    (h : 0 ≤ quadratic z r) (he : quadratic z t = 0) : 0 < z.b ∧ 0 < z.g := by
  have hk : r+t ≤ z.b := by
    apply sub_nonpos.mp
    apply nonpos_of_mul_nonneg_left _ (sub_neg.mpr ht)
    unfold quadratic at h he
    linarith
  have ht' := hr.trans ht
  refine ⟨(add_pos hr ht').trans_le hk,?_⟩
  unfold quadratic at he
  linarith [mul_pos ht' (show 0 < z.b-t by linarith)]

namespace Finite
variable (s : Finite F p h u a k T)
include s

lemma valid (hc : 0 < b) (hv : ∀ᶠ i in F, (p i).passes (u i)) :
    ∀ᶠ i in F, ValidZ b (fullZoom b (h i) (p i) (u i)) := by
  filter_upwards [s.pos,hv] with i hp hi
  refine ⟨div_pos hp hc,one_pos,?_⟩
  rwa [fullZoom_field hc hp,fullZoom_height hc hp]

lemma polys [NeBot F] (hb : Tendsto (fun i => (p i).b/h i) F (𝓝 b))
    (hg : Tendsto (fun i => (p i).B/(h i)^2) F (𝓝 g))
    (hv : ∀ᶠ i in F, (p i).passes (u i)) :
    (∀ t ≥ foot a k T, 0 ≤ quadratic (bounded a k b g) t) ∧
    (∀ t ≥ foot (-a) k T, 0 ≤ quadratic (bounded a k b g).flip t) := by
  obtain ⟨_,_,_,_,he⟩ := pair_slow a s.regular 0 0
  obtain ⟨c,_,hc⟩ := he.exists
  obtain ⟨_,⟨f⟩,⟨r⟩⟩ := hc.exists
  obtain ⟨hl,hr,_⟩ := limit_polynomials rfl (s.full_chart c hb hg) f r
    (s.valid f.exit.scale hv)
  rw [show (bounded a k b g).m = 1 from rfl,one_mul] at hl hr
  exact ⟨hl,hr⟩

theorem cut_cases [NeBot F] (s' : Finite F p h u' a k T') (hT : T < T')
    (hb : Tendsto (fun i => (p i).b/h i) F (𝓝 b))
    (hg : Tendsto (fun i => (p i).B/(h i)^2) F (𝓝 g))
    (hv : ∀ᶠ i in F, (p i).passes (u' i)) :
    BothOrd (bounded a k b g) T ∨
      (0 < b ∧ 0 < g) ∨
      (0 < g ∧ OrdinaryAt (bounded a k b g) T ∧
        ∃ y ≥ foot (-a) k T, quadratic (bounded a k b g).flip y = 0) := by
  obtain ⟨hl,hr⟩ := s'.polys hb hg hv
  have h₁ := s'.regular.foot_anti ⟨s.regular.1,hT⟩ a
  have h₂ := s'.regular.foot_anti ⟨s.regular.1,hT⟩ (-a)
  rcases strict_or_stop (s.regular.foot_pos a) (p := bounded a k b g)
    (fun t ht => hl _ (h₁.le.trans ht)) with h|⟨t,ht,he⟩
  · have ho : OrdinaryAt (bounded a k b g) T := ⟨rfl,rfl,h⟩
    rcases strict_or_stop (s.regular.foot_pos (-a)) (p := (bounded a k b g).flip)
      (fun t ht => hr _ (h₂.le.trans ht)) with h'|⟨t,ht,he⟩
    · exact Or.inl ⟨ho,rfl,by simp [bounded,Settings.δ],h'⟩
    exact Or.inr (Or.inr ⟨(stop_after (s'.regular.foot_pos _) (h₂.trans_le ht)
      (hr _ le_rfl) he).2,ho,t,ht,he⟩)
  exact Or.inr (Or.inl (stop_after (s'.regular.foot_pos _) (h₁.trans_le ht) (hl _ le_rfl) he))

end Finite
end CrossZero.UpperArc
