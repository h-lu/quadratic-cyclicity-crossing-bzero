module

public import CrossZero.EquatorSigned
public import CrossZero.CutAll

@[expose] public section

/-! A zero of the return comparison on the unbounded positive-force
end is simple and has the physical orientation. This module treats
the bounded lower scale, without excluding either center locus. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc
open Horizontal
variable {ι : Type*} {F : Filter ι} {P : ι → Params} {h u L : ι → ℝ}
    {a k T c v M m β γ : ℝ} {Z : ι → Zoom}
namespace Escape
open Equator
variable {N : ℕ} {b : Chart (outer M) (8+1)} {w : Weight b (N+1)}
    {f : Leg w c v a} {g : Leg w c v (-a)}
variable (s : Escape F P h u a 1)
open Center
open Peak (atTime sampled Inside family)
variable {p : Settings}
include s

lemma inside_cuts (ha : |a| < 2) (hv : ∀ᶠ i in F, (P i).passes (u i)) :
    ∃ ε > 0, ∀ t ∈ Ioc 0 ε, ∀ᶠ i in F, (P i).passes (cut h t i) := by
  obtain ⟨ε,hε,ho⟩ := s.equator_span ha
  refine ⟨ε,hε,?_⟩
  intro t ht
  filter_upwards [hv,ho,s.clock_limit.eventually (gt_mem_nhds ht.1)] with i hi hh hc
  exact (hh hi t ⟨hc.le,ht.2⟩).passes

variable [NeBot F]

theorem equator_bounded (ha : |a| < 2)
    (hb : Tendsto (fun i => (P i).b/h i) F (𝓝 β))
    (hg : Tendsto (fun i => (P i).B/(h i)^2) F (𝓝 γ))
    (hv : ∀ᶠ i in F, (P i).passes (u i)) (hα : ∀ᶠ i in F, 0 ≤ (P i).α)
    (hd : ∀ᶠ i in F, 0 < (P i).phaseDefect ∧ |(P i).δ| ≤ (P i).phaseDefect) :
    ∀ᶠ i in F, (P i).D 1 (u i) = 0 → (P i).directed (u i) := by
  obtain ⟨M,_,b,w,he⟩ := Equator.pair ha 0
  obtain ⟨c,hc⟩ := he.exists
  obtain ⟨v,f,g,hm⟩ := hc.2.exists
  obtain ⟨A,C,R,hs,hr⟩ := s.bounded_ratio f g ha hm hb hg hd
  obtain ⟨ε,hε,hi⟩ := Peak.inside_interval hr
  obtain ⟨d,hd',ho⟩ := s.equator_span ha
  let t := min ε d / 2
  have ht : 0 < t := half_pos (lt_min hε hd')
  have ht' : t < ε := (half_lt_self (lt_min hε hd')).trans_le (min_le_left _ _)
  have ht'' : t ≤ d := (half_lt_self (lt_min hε hd')).le.trans (min_le_right _ _)
  have hq : ∀ᶠ i in F, (P i).passes (cut h t i) ∧ (P i).passes (cut h (t/2) i) := by
    filter_upwards [ho,hv,s.clock_limit.eventually (gt_mem_nhds (half_pos ht))] with i hh hh' hu
    exact ⟨(hh hh' t ⟨hu.le.trans (half_lt_self ht).le,ht''⟩).passes,
      (hh hh' (t/2) ⟨hu.le,(half_lt_self ht).le.trans ht''⟩).passes⟩
  have hc' := (s.finite_cut (Equator.regular ht)).general_cut
    (s.finite_cut (Equator.regular (half_pos ht))) (one_div_lt_one_div_of_lt
      (half_pos ht) (half_lt_self ht)) hb hg (hq.mono fun _ h => h.1)
        (hq.mono fun _ h => h.2) hα hd
  filter_upwards [hc',hs,hi,ho,hv,s.endpoint,s.pos,s.clock_limit.eventually (gt_mem_nhds ht)]
    with i hh hh' hi' ho' hv' he hp hu
  have hpass (r) (hr : r ∈ Icc (clock h u i) t) :=
    ho' hv' r (Icc_subset_Icc le_rfl ht'' hr)
  have hder (r) (hr : r ∈ Icc (clock h u i) t) :=
    hi' r ⟨he.1.trans_le hr.1,hr.2.trans_lt ht'⟩
  have hcrit := Peak.Prefix.decreasing (q := level h i) (R := R i) (A := A i)
    hu.le hh (fun r hr => ((hpass _ hr).D_smooth 1).here.differentiableAt (by simp))
    (fun r hr => level_d hp (he.1.trans_le hr.1)) hh'
      (fun r hr => ⟨(hder r hr).1,(hder r hr).2 (hpass _ hr)⟩)
  rw [he.2] at hcrit
  exact hcrit.directed

end Escape
end CrossZero.UpperArc
