module

public import CrossZero.PoleSigned
public import CrossZero.CutAll

@[expose] public section

/-! Transfer the finite cut orientation to the actual upper turn. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc
open Horizontal
variable {ι : Type*} {F : Filter ι} {P : ι → Params} {h u L : ι → ℝ}
    {a k T c v M m β γ : ℝ} {Z : ι → Zoom}
namespace Escape
open Equator
variable {N J : ℕ} {b : Chart (outer M) (8+1)} {w : Weight b (N+1)} {l : ℝ}
variable (s : Escape F P h u a 1)
open Peak (Inside)
include s

variable [NeBot F]

theorem pole_bounded (ha : 2 < a)
    (hb : Tendsto (fun i => (P i).b/h i) F (𝓝 β))
    (hg : Tendsto (fun i => (P i).B/(h i)^2) F (𝓝 γ))
    (hv : ∀ᶠ i in F, (P i).passes (u i)) (hα : ∀ᶠ i in F, 0 ≤ (P i).α)
    (hd : ∀ᶠ i in F, 0 < (P i).phaseDefect ∧ |(P i).δ| ≤ (P i).phaseDefect) :
    ∀ᶠ i in F, (P i).D 1 (u i) = 0 → (P i).directed (u i) := by
  obtain ⟨M,_,b,w,he⟩ := Pole.pair ha 0
  obtain ⟨c,hc⟩ := he.exists
  obtain ⟨J,hJ⟩ := hc.exists
  obtain ⟨v,f,l,⟨g⟩⟩ := hJ.exists
  obtain ⟨A,C,R,hs,hr⟩ := s.pole_ratio f g ha hb hg hd
  obtain ⟨ε,hε,hi⟩ := Peak.inside_interval hr
  obtain ⟨d,hd',ho⟩ := s.pole_span f g
  let t := min ε d / 2
  have ht : 0 < t := half_pos (lt_min hε hd')
  have ht' : t < ε := (half_lt_self (lt_min hε hd')).trans_le (min_le_left _ _)
  have ht'' : t ≤ d := (half_lt_self (lt_min hε hd')).le.trans (min_le_right _ _)
  have hq : ∀ᶠ i in F, (P i).passes (radius J h i t) ∧ (P i).passes (radius J h i (t/2)) := by
    filter_upwards [ho,hv,(s.rootTime_t g.power).eventually (gt_mem_nhds (half_pos ht))] with i hh hh' hu
    exact ⟨(hh hh' t ⟨hu.le.trans (half_lt_self ht).le,ht''⟩).passes,
      (hh hh' (t/2) ⟨hu.le,(half_lt_self ht).le.trans ht''⟩).passes⟩
  have ht₁ := pow_pos ht J
  have ht₂ := pow_pos (half_pos ht) J
  have ht₃ : (t/2)^J < t^J := pow_lt_pow_left₀ (half_lt_self ht) (half_pos ht).le g.power.ne'
  have hc' := (s.finite_cut (Equator.regular ht₁)).general_cut
    (s.finite_cut (Equator.regular ht₂)) (one_div_lt_one_div_of_lt
      ht₂ ht₃) hb hg (hq.mono fun _ h => h.1)
        (hq.mono fun _ h => h.2) hα hd
  filter_upwards [hc',hs,hi,ho,hv,s.radius_end g.power,s.pos,(s.rootTime_t g.power).eventually (gt_mem_nhds ht)]
    with i hh hh' hi' ho' hv' he hp hu
  have hpass (r) (hr : r ∈ Icc (rootTime J h u i) t) :=
    ho' hv' r (Icc_subset_Icc le_rfl ht'' hr)
  have hder (r) (hr : r ∈ Icc (rootTime J h u i) t) :=
    hi' r ⟨he.1.trans_le hr.1,hr.2.trans_lt ht'⟩
  have hcrit := Peak.Prefix.decreasing (q := radius J h i) (R := R i) (A := A i)
    hu.le hh (fun r hr => ((hpass _ hr).D_smooth 1).here.differentiableAt (by simp))
    (fun r hr => radius_d g.power hp (he.1.trans_le hr.1)) hh'
      (fun r hr => ⟨(hder r hr).1,(hder r hr).2 (hpass _ hr)⟩)
  rw [he.2] at hcrit
  exact hcrit.directed

end Escape
end CrossZero.UpperArc
