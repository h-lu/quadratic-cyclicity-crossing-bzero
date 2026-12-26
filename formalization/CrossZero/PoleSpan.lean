module

public import CrossZero.PoleDrift
public import CrossZero.EquatorSigned

@[expose] public section

/-! The physical interval from an unbounded turn to a fixed
finite cut, with one ramification throughout the interval. -/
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
variable (f : Leg w c v a) (g : Pole.Shot w c v (-a) l J)

def rootTime (J : ℕ) (h u : ι → ℝ) (i : ι) := (clock h u i)^((J:ℝ)⁻¹)
def radius (J : ℕ) (h : ι → ℝ) (i : ι) (t : ℝ) := level h i (t^J)

lemma radius_eq {i : ι} (P : ι → Params) (hc : 0 < c) (h : ι → ℝ) (J : ℕ) (t : ℝ) :
    Pole.height c J (coord c h P i t) = radius J h i t := level_eq P hc _ _

lemma radius_d {i : ι} {t : ℝ} (hj : 0 < J) (hp : 0 < h i) (ht : 0 < t) :
    ∃ d < 0, HasDerivAt (radius J h i) d t := by
  obtain ⟨d,hd,he⟩ := level_d hp (pow_pos ht J)
  have hh := he.comp t (Pole.power_d hj ht)
  exact ⟨_,mul_neg_of_neg_of_pos hd (by unfold Pole.clock;positivity),hh⟩

include s

lemma rootTime_t (hj : 0 < J) : Tendsto (rootTime J h u) F (𝓝 0) :=
  ((Pole.coord_t a hj).comp (s.coord_t 1)).snd_nhds

lemma radius_end (hj : 0 < J) :
    ∀ᶠ i in F, 0 < rootTime J h u i ∧ radius J h i (rootTime J h u i) = u i := by
  filter_upwards [s.endpoint] with i hi
  exact ⟨Real.rpow_pos_of_pos hi.1 _,by rw [radius,rootTime,Peak.root_pow hj hi.1,hi.2]⟩

theorem pole_drift (ha : 2 < a) (N : ℕ) : ∀ᶠ i in F, (P i).root (u i) →
    |(P i).δ| ≤ (h i)^N * (P i).phaseDefect := by
  obtain ⟨c,hc,hc'⟩ := ((Pole.drift_scaled ha N).and self_mem_nhdsWithin).exists
  have hc'' : 0 < c := hc'
  filter_upwards [(s.coord_t c).eventually hc,s.pos,s.endpoint] with i hi hp ht
  have hi' := hi (div_pos hp hc'') ht.1
  rw [level_eq P hc'',ht.2,show (coord c h P i (clock h u i)).1.actual c = P i
    from physical_field hc'' hp (P i) 0] at hi'
  simpa only [coord,physical,Settings.m,mul_div_cancel₀ _ hc''.ne'] using hi'

include f g in
theorem pole_span :
    ∃ ε > 0, ∀ᶠ i in F, (P i).passes (u i) →
      ∀ t ∈ Icc (rootTime J h u i) ε, (P i).openTurn (radius J h i t) := by
  have hs := f.station.exit.scale
  have hj := (s.coord_joint c).eventually ((Pole.near f g).and
    ((Pole.Branch.turn_t a g.power).eventually (Equator.high hs a 0)))
  obtain ⟨ε,hε,hj'⟩ := Peak.inside_interval hj
  refine ⟨ε/2,half_pos hε,?_⟩
  filter_upwards [hj',s.pos,s.radius_end g.power] with i hi hp ht ho
  let p := (physical c (h i) (P i) 0).1
  have hp' : p.actual c = P i := physical_field hs hp (P i) 0
  have hm : 0 < p.m := div_pos hp hs
  have hh (t) (hrt : t ∈ Icc (rootTime J h u i) (ε/2)) : Pole.Both f g (p,t) ∧
      (p.actual c).regular (Pole.height c J (p,t)) := by
    have h₁ := ht.1.trans_le hrt.1
    have hi' := hi t ⟨h₁,hrt.2.trans_lt (half_lt_self hε)⟩
    exact ⟨hi'.1 hm h₁,(hi'.2 hm (pow_pos h₁ J)).2⟩
  have hr : (p.actual c).passes (Pole.height c J (p,rootTime J h u i)) := by
    rwa [hp',show Pole.height c J (p,rootTime J h u i) = radius J h i (rootTime J h u i)
      from radius_eq P hs _ _ _,ht.2]
  have hx := Moving.interior (q := fun t => Pole.height c J (p,t)) (m := Pole.clock J) (p := p)
    (y := fun t => f.L (p,t^J)) (z := fun t => g.L (p.flip,t))
    (u := fun t => f.rate (p,t^J)) (j := fun t => g.speed (p.flip,t))
      (fun t ht => (hh t ht).1) (fun t ht => (hh t ht).2) hr
  intro t hrt
  rw [← hp',← radius_eq P hs]
  exact hx t hrt

theorem pole_opens (ha : 2 < a) : ∀ᶠ i in F,
    (P i).passes (u i) ↔ (P i).openTurn (u i) := by
  obtain ⟨M,_,b,w,he⟩ := Pole.pair ha 0
  obtain ⟨c,hc⟩ := he.exists
  obtain ⟨J,hJ⟩ := hc.exists
  obtain ⟨v,f,l,⟨g⟩⟩ := hJ.exists
  obtain ⟨ε,hε,hh⟩ := s.pole_span f g
  filter_upwards [hh,s.radius_end g.power,(s.rootTime_t g.power).eventually (gt_mem_nhds hε)]
    with i hi ht hu
  exact ⟨fun ho => ht.2 ▸ (hi ho _ (left_mem_Icc.mpr hu.le)),fun ho => ho.passes⟩

end Escape
end CrossZero.UpperArc
