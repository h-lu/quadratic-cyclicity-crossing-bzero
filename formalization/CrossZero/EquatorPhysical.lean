module

public import CrossZero.EquatorBalance
public import CrossZero.UnboundedTurn
public import CrossZero.GateSpan

@[expose] public section

/-! Open passage, small drift at a closure, and a common physical
interval with the original field fixed as h²Q goes to infinity. -/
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

lemma level_d {h : ι → ℝ} {i : ι} {t : ℝ} (hp : 0 < h i) (ht : 0 < t) :
    ∃ d < 0, HasDerivAt (level h i) d t := by
  have hv := ((hasDerivAt_const t (1:ℝ)).div (hasDerivAt_id' t) ht.ne').div_const ((h i)^2)
  exact ⟨_,by simp only [zero_mul,one_mul,zero_sub];exact
    div_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by norm_num) (by positivity)) (by positivity),hv⟩

def coord (c : ℝ) (h : ι → ℝ) (P : ι → Params) (i : ι) (t : ℝ) : Family :=
  ((physical c (h i) (P i) 0).1,t)

lemma level_eq {i : ι} (P : ι → Params) (hc : 0 < c) (h : ι → ℝ) (t : ℝ) :
    top c (coord c h P i t) = level h i t := by
  simp only [top,coord,physical,Settings.m,mul_div_cancel₀ _ hc.ne',level]

include s

lemma coord_t (c : ℝ) :
    Tendsto (fun i => coord c h P i (clock h u i)) F (𝓝 (tip a)) :=
  (s.chart c).prodMk_nhds s.clock_limit

lemma coord_joint (c : ℝ) :
    Tendsto (fun y : ι × ℝ => coord c h P y.1 y.2) (Peak.Inside F) (𝓝 (tip a)) :=
  (((s.chart c).comp tendsto_fst).prodMk_nhds tendsto_snd).mono_left Peak.inside_le

theorem equator_drift (ha : |a| < 2) (N : ℕ) : ∀ᶠ i in F, (P i).root (u i) →
    |(P i).δ| ≤ (h i)^N * (P i).phaseDefect := by
  obtain ⟨c,hc,hc'⟩ := ((drift_scaled ha N).and self_mem_nhdsWithin).exists
  have hc'' : 0 < c := hc'
  filter_upwards [(s.coord_t c).eventually hc,s.pos,s.endpoint] with i hi hp ht
  have hi' := hi (div_pos hp hc'') ht.1
  rw [level_eq P hc'',ht.2,show (coord c h P i (clock h u i)).1.actual c = P i
    from physical_field hc'' hp (P i) 0] at hi'
  simpa only [coord,physical,Settings.m,mul_div_cancel₀ _ hc''.ne'] using hi'

theorem equator_span (ha : |a| < 2) :
    ∃ ε > 0, ∀ᶠ i in F, (P i).passes (u i) →
      ∀ t ∈ Icc (clock h u i) ε, (P i).openTurn (level h i t) := by
  obtain ⟨M,_,b,w,he⟩ := Equator.pair ha 0
  obtain ⟨c,hc⟩ := he.exists
  obtain ⟨v,f,g,_⟩ := hc.2.exists
  have hs := f.station.exit.scale
  have hj := (s.coord_joint c).eventually ((Equator.near f g).and (Equator.high hs a 0))
  obtain ⟨ε,hε,hj'⟩ := Peak.inside_interval hj
  refine ⟨ε/2,half_pos hε,?_⟩
  filter_upwards [hj',s.pos,s.endpoint] with i hi hp ht ho
  let p := (physical c (h i) (P i) 0).1
  have hp' : p.actual c = P i := physical_field hs hp (P i) 0
  have hm : 0 < p.m := div_pos hp hs
  have hh (t) (hrt : t ∈ Icc (clock h u i) (ε/2)) : PairAt w c v f g (p,t) ∧
      (p.actual c).regular (top c (p,t)) := by
    have h₁ := ht.1.trans_le hrt.1
    have hi' := hi t ⟨h₁,hrt.2.trans_lt (half_lt_self hε)⟩
    exact ⟨hi'.1 hm h₁,(hi'.2 hm h₁).2⟩
  have hr : (p.actual c).passes (top c (p,clock h u i)) := by
    rwa [hp',show top c (p,clock h u i) = level h i (clock h u i) from level_eq P hs _ _,ht.2]
  have hx := Moving.interior (q := fun t => top c (p,t)) (m := id) (p := p)
    (y := fun t => f.L (p,t)) (z := fun t => g.L (p.flip,t))
    (u := fun t => f.rate (p,t)) (j := fun t => g.rate (p.flip,t))
      (fun t ht => (hh t ht).1) (fun t ht => (hh t ht).2) hr
  intro t hrt
  rw [← hp',← level_eq P hs]
  exact hx t hrt

theorem equator_opens (ha : |a| < 2) : ∀ᶠ i in F,
    (P i).passes (u i) ↔ (P i).openTurn (u i) := by
  obtain ⟨ε,hε,he⟩ := s.equator_span ha
  filter_upwards [he,s.endpoint,s.clock_limit.eventually (gt_mem_nhds hε)] with i hi ht hu
  exact ⟨fun ho => ht.2 ▸ (hi ho _ (left_mem_Icc.mpr hu.le)),fun ho => ho.passes⟩

end Escape
end CrossZero.UpperArc
