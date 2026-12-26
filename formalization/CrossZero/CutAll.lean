module

public import CrossZero.CutValues
import all Mathlib.Basic.Real.Basic

@[expose] public section

/-! A signed entrance rule for every limiting k. Interior contacts
are double and are handled on the true, open passage domain. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.UpperArc
open Horizontal
variable {a k T T' b g t : ℝ} {ι : Type*} {F : Filter ι} {p : ι → Params}
    {h u u' L : ι → ℝ}

lemma Regular.right_symmetric (h : Regular k T) (ht : 0 < t) :
    0 < leadingN (bounded 0 k (-2*t) (t^2)) T := by
  rw [h.leadingN_one (p := bounded 0 k (-2*t) (t^2)) rfl]
  apply mul_pos (h.factorN_pos _)
  change 0 < -(-2*t+0)-0*(t^2-k)*slopeS 0 k T
  linarith

lemma Regular.flip_ord (h : Regular k T) (hb : 0 < b) (hg : 0 < g) :
    OrdinaryAt (bounded a k b g).flip T := by
  refine ⟨rfl,rfl,h.foot_pos (-a),fun r hr => ?_⟩
  rw [dual,Settings.flip_b,Settings.flip_g]
  change 0 < 1- -b*r+g*r^2
  rw [neg_mul,sub_neg_eq_add]
  have hh := hr.1
  positivity

namespace Finite
variable [NeBot F] (s : Finite F p h u a k T)
include s

theorem general_cut (s' : Finite F p h u' a k T') (hT : T < T')
    (hb : Tendsto (fun i => (p i).b/h i) F (𝓝 b))
    (hg : Tendsto (fun i => (p i).B/(h i)^2) F (𝓝 g))
    (hv : ∀ᶠ i in F, (p i).passes (u i)) (hv' : ∀ᶠ i in F, (p i).passes (u' i))
    (ha : ∀ᶠ i in F, 0 ≤ (p i).α)
    (hd : ∀ᶠ i in F, 0 < (p i).phaseDefect ∧ |(p i).δ| ≤ (p i).phaseDefect) :
    ∀ᶠ i in F, Peak.Prefix ((p i).D 1) (p i).signedPhase (u i) := by
  have ha' : 0 ≤ a := ge_of_tendsto s.tilt (by
    filter_upwards [ha,s.pos] with i hi hh
    exact div_nonneg hi hh.le)
  obtain ⟨hl,hr⟩ := s'.polys hb hg hv'
  have h₁ := s'.regular.foot_anti ⟨s.regular.1,hT⟩ a
  have h₂ := s'.regular.foot_anti ⟨s.regular.1,hT⟩ (-a)
  rcases strict_or_stop (s.regular.foot_pos a) (p := bounded a k b g)
    (fun t ht => hl _ (h₁.le.trans ht)) with h|⟨t,ht,he⟩
  · have ho : OrdinaryAt (bounded a k b g) T := ⟨rfl,rfl,h⟩
    rcases strict_or_stop (s.regular.foot_pos (-a)) (p := (bounded a k b g).flip)
      (fun t ht => hr _ (h₂.le.trans ht)) with h'|⟨t,ht,he⟩
    · have H : BothOrd (bounded a k b g) T := ⟨ho,rfl,rfl,h'⟩
      filter_upwards [s.ordinary_cut hb hg H,hd] with i hi hh
      exact hi.2 hh.1 hh.2
    have hp := s.right_value hb hg hv ho ⟨t,ht,he⟩
    obtain ⟨hB,hG⟩ := double_stop (h₂.trans_le ht) hr he
    have hB' : b = -2*t := by change -b = 2*t at hB;linarith
    change g = t^2 at hG
    subst b g
    by_cases h0 : a = 0 ∨ t^2 ≤ k
    · have hN : 0 < leadingN (bounded a k (-2*t) (t^2)) T := by
        rcases h0 with rfl|hg'
        · exact s.regular.right_symmetric ((s.regular.foot_pos _).trans_le ht)
        exact s.regular.right_positive ht hg'
      filter_upwards [hp,s.lead_pos hb hg hv hN] with i hi hj
      exact ⟨fun _ _ => hi,fun _ hm => (hj.not_ge hm).elim⟩
    push Not at h0
    filter_upwards [hp,s.high_gap hg h0.2,s.tilt.eventually (lt_mem_nhds (ha'.lt_of_ne h0.1.symm)),
      s.pos] with i hi hj hm hh
    exact Peak.Prefix.of_pos (mul_pos (((div_pos_iff.mp hm).resolve_right (fun h => h.2.not_ge hh.le)).1) (sub_pos.mpr hj)) hi
  obtain ⟨hB,hG⟩ := stop_after (s'.regular.foot_pos _) (h₁.trans_le ht) (hl _ le_rfl) he
  have hn := s.lead_neg hb hg hv (s.regular.left_negative ha' hB hG)
  have hp := s.left_value hb hg hv (s.regular.flip_ord hB hG) ⟨t,ht,he⟩
  filter_upwards [hp,hn] with i hi hj
  exact ⟨fun _ hm => (hj.not_ge hm).elim,fun _ _ => hi⟩

end Finite
end CrossZero.UpperArc
