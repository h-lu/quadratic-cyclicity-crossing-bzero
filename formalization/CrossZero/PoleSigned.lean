module

public import CrossZero.PoleBalance
public import CrossZero.PoleSpan

@[expose] public section

/-! Restore the physical comparison and signed parameter. -/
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
open Center
open Peak (atTime sampled Inside family)
variable {p : Settings}
include s

lemma pole_sign (f : Leg w c v a) (g : Pole.Shot w c v (-a) l J)
    (hr : Peak.Represents F P h c Z) (ht : Tendsto Z F (𝓝 ((0:ℝ),p,0)))
    (hd : p.δ = 0) (hk : p.k = 1) (ha : p.a = a) :
    ∀ᶠ y in Inside F, (P y.1).openTurn (radius J h y.1 y.2) →
      ∃ e > 0, deriv ((P y.1).D 1) (radius J h y.1 y.2) = e*Pole.comparison f g (sampled Z y) := by
  have hc := f.station.exit.scale
  have hj := (Peak.sampled_lim ht).eventually (Pole.sign f g hd hk ha)
  filter_upwards [hj,tendsto_fst.eventually (hr.laws hc s.pos),Peak.inside_time] with y hh hi hs
  have he := hh hi.1 hi.2.1 hs
  have hq : Pole.height c J (zoom (sampled Z y)) = radius J h y.1 y.2 := by
    change (1/y.2^J)/(c*(zoom (Z y.1)).1.m)^2 = _
    rw [hi.2.2.2];rfl
  rw [hq,show UpperArc.field c (sampled Z y) = P y.1 from hi.2.2.1] at he
  exact he

lemma pole_ratio (f : Leg w c v a) (g : Pole.Shot w c v (-a) l J) (ha : 2 < a)
    (hb : Tendsto (fun i => (P i).b/h i) F (𝓝 β))
    (hg : Tendsto (fun i => (P i).B/(h i)^2) F (𝓝 γ))
    (hd : ∀ᶠ i in F, 0 < (P i).phaseDefect ∧ |(P i).δ| ≤ (P i).phaseDefect) :
    ∃ A C : ι → ℝ, ∃ R : ι → ℝ → ℝ, (∀ᶠ i in F, ∃ e > 0, (P i).signedPhase = e*C i) ∧
      ∀ᶠ y in Inside F, deriv (R y.1) y.2 < 0 ∧ ((P y.1).openTurn (radius J h y.1 y.2) →
        ∃ e < 0, deriv ((P y.1).D 1) (radius J h y.1 y.2) = e*(A y.1+C y.1*R y.1 y.2)) := by
  let Y := family c h h P
  let X := decodeZ c ∘ Y
  have hc := f.station.exit.scale
  have ht := s.bounded_lim c hb hg
  have hx := (decode_limit c a 1 0 β γ).comp ht
  have hz : Peak.Represents F P h c Y := Peak.represents hc s.pos
  have he : ∀ᶠ i in F, chartZ c (X i) = Y i ∧ 0 < rad (X i).1 ∧
      UpperArc.field c (chartZ c (X i)) = P i := by
    filter_upwards [hz.laws hc s.pos,s.pos] with i hi hp
    have hh := chartZ_decode c (z := Y i) (div_self hp.ne')
    exact ⟨hh,hi.1,(congrArg (UpperArc.field c) hh).trans hi.2.2.1⟩
  have hh : ∀ᶠ i in F, 0 < (UpperArc.field c (chartZ c (X i))).phaseDefect ∧
      |(X i).2| ≤ (UpperArc.field c (chartZ c (X i))).phaseDefect := by
    filter_upwards [he,hd] with i hi hh
    rw [hi.2.2];exact hh
  obtain ⟨R,hR⟩ := Pole.decompose f g hx (he.mono fun _ hi => hi.2.1) hh
  refine ⟨fun i => (X i).1.2,fun i => (X i).1.1.2,R,?_,?_⟩
  · have hh' : Tendsto (fun i => (X i).1.1.1.1) F (𝓝 (basePt 1 0)) :=
      hx.fst_nhds.fst_nhds.fst_nhds.fst_nhds
    have hp' : Tendsto (fun i => (X i).1.1.1.2) F (𝓝 a) :=
      hx.fst_nhds.fst_nhds.fst_nhds.snd_nhds
    filter_upwards [he,hh'.eventually (ok c 1 0),hp'.eventually (lt_mem_nhds (zero_lt_two.trans ha))]
      with i hi hu hi'
    have hp : 0 < scale c (X i) := mul_pos hc hi.2.1
    refine ⟨_,mul_pos (pow_pos hp 3) hi',?_⟩
    rw [← hi.2.2,chartZ_signed hu,coef,mul_assoc]
  filter_upwards [hR,tendsto_fst.eventually he,s.pole_sign f g hz ht rfl rfl rfl]
    with y hy hi hu
  refine ⟨hy.1,fun ho => ?_⟩
  obtain ⟨e,he',heq⟩ := hu ho
  obtain ⟨d,hd',hdq⟩ := hy.2
  change Pole.comparison f g (atTime (chartZ c (X y.1)) y.2) = _ at hdq
  rw [hi.1] at hdq
  exact ⟨_,mul_neg_of_pos_of_neg he' hd',heq.trans ((congrArg (e*·) hdq).trans (mul_assoc _ _ _).symm)⟩

end Escape
end CrossZero.UpperArc
