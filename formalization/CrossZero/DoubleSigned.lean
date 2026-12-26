module

public import CrossZero.DoubleBalance
public import CrossZero.EquatorSigned
public import CrossZero.EscapeOuter

@[expose] public section

/-! The two limiting regimes, in physical coordinates on an
arbitrary patch. No condition is imposed at invalid coordinates. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Double
open Horizontal Fiber Equator Pole
open Saddle hiding ref tip
variable {a c l u s t v β κ : ℝ} {p : Settings} {z : Plane} {x : Family}

variable {K : Set BasePoint} {b : Chart K (8+1)}
  {N : ℕ} {w : Weight b (N+1)} {U V m r e : ℝ} {g : Sector c κ} {d : g.Timing}
open Real
variable {f : Leg w c v 2}
open Center
open Peak (atTime adjustTime)
variable {h : Patch d b v e} {z : Zoom} {A G : ℝ}
namespace Test
variable (j : Test h f)
variable {ι : Type*} {F : Filter ι} {X : ι → Data} {P : ι → Params} {H U₀ : ι → ℝ}
  {γ : ℝ} {Z : ι → Zoom}
open Escape (coord)
open Peak (family sampled)
variable (s₀ : Escape F P H U₀ 2 1)

lemma restore (hz : Peak.Represents F P H c Z) :
    ∀ᶠ y in F ×ˢ 𝓝 e, 0 < (sampled Z y).1 ∧ zoom (sampled Z y) = Escape.coord c H P y.1 y.2 := by
  filter_upwards [tendsto_fst.eventually hz] with y hh
  exact ⟨hh.1,Prod.ext hh.2 rfl⟩

include j s₀

lemma bounded_test
    (hb : Tendsto (fun i => (P i).b/H i) F (𝓝 β))
    (hg : Tendsto (fun i => (P i).B/(H i)^2) F (𝓝 γ))
    (hd : ∀ᶠ i in F, 0 < (P i).phaseDefect ∧ |(P i).δ| ≤ (P i).phaseDefect) :
    ∃ A C : ι → ℝ, ∃ R : ι → ℝ → ℝ, (∀ᶠ i in F, ∃ ρ > 0, (P i).signedPhase = ρ*C i) ∧
      ∀ᶠ y in F ×ˢ 𝓝 e, deriv (R y.1) y.2 < 0 ∧ (h.live (Escape.coord c H P y.1 y.2) →
        (P y.1).openTurn (h.level (Escape.coord c H P y.1 y.2)) →
        ∃ e < 0, deriv ((P y.1).D 1) (h.level (Escape.coord c H P y.1 y.2)) = e*(A y.1+C y.1*R y.1 y.2)) := by
  let Y := family c H H P
  let X := decodeZ c ∘ Y
  have hc := f.station.exit.scale
  have ht := s₀.bounded_lim c hb hg
  have hx := (decode_limit c 2 1 0 β γ).comp ht
  have hz : Peak.Represents F P H c Y := Peak.represents hc s₀.pos
  have he : ∀ᶠ i in F, chartZ c (X i) = Y i ∧ 0 < rad (X i).1 ∧
      UpperArc.field c (chartZ c (X i)) = P i := by
    filter_upwards [hz.laws hc s₀.pos,s₀.pos] with i hi hp
    have hh := chartZ_decode c (z := Y i) (div_self hp.ne')
    exact ⟨hh,hi.1,(congrArg (UpperArc.field c) hh).trans hi.2.2.1⟩
  have hh : ∀ᶠ i in F, 0 < (UpperArc.field c (chartZ c (X i))).phaseDefect ∧
      |(X i).2| ≤ (UpperArc.field c (chartZ c (X i))).phaseDefect := by
    filter_upwards [he,hd] with i hi hh
    rw [hi.2.2];exact hh
  obtain ⟨R,hR⟩ := j.balance (X := X) (G := γ-1) (A := β+2) hx (he.mono fun _ hi => hi.2.1) hh
  refine ⟨fun i => (X i).1.2,fun i => (X i).1.1.2,R,?_,?_⟩
  · have hh' : Tendsto (fun i => (X i).1.1.1.1) F (𝓝 (basePt 1 0)) :=
      hx.fst_nhds.fst_nhds.fst_nhds.fst_nhds
    have hp' : Tendsto (fun i => (X i).1.1.1.2) F (𝓝 2) :=
      hx.fst_nhds.fst_nhds.fst_nhds.snd_nhds
    filter_upwards [he,hh'.eventually (ok c 1 0),hp'.eventually (lt_mem_nhds zero_lt_two)]
      with i hi hu hi'
    have hp : 0 < Center.scale c (X i) := mul_pos hc hi.2.1
    refine ⟨_,mul_pos (pow_pos hp 3) hi',?_⟩
    rw [← hi.2.2,chartZ_signed hu,coef,mul_assoc]
  filter_upwards [hR,tendsto_fst.eventually he,restore hz] with y hy hi hu
  refine ⟨hy.1,fun hm ho => ?_⟩
  have hj : atTime (chartZ c (X y.1)) y.2 = sampled Y y := congrArg (fun z => atTime z y.2) hi.1
  have hl := hy.2
  simp only [hj,Patch.height,Patch.focus,hu.2] at hl
  have ha : UpperArc.field c (sampled Y y) = P y.1 := by rw [← hi.2.2,hi.1];rfl
  rw [ha] at hl
  exact hl ⟨hu.1,show h.live (zoom (sampled Y y)) by rw [hu.2];exact hm⟩ ho

lemma outward {L : ι → ℝ} (q : FarScale F P H L β) :
    (∀ᶠ i in F, 0 < (P i).signedPhase) ∧
    ∀ᶠ y in F ×ˢ 𝓝 e, h.live (Escape.coord c H P y.1 y.2) →
      (P y.1).openTurn (h.level (Escape.coord c H P y.1 y.2)) →
        deriv ((P y.1).D 1) (h.level (Escape.coord c H P y.1 y.2)) < 0 := by
  have hc := f.station.exit.scale
  let Y := family c L H P
  let p : Settings := ((0,2),(1,β),(1,0))
  have hz : Peak.Represents F P H c Y := Peak.represents hc q.pos
  have ht : Tendsto Y F (𝓝 ((0:ℝ),p,0)) :=
    s₀.scale_limit c q.small q.ratio q.slow (tendsto_const_nhds.congr' (q.unit.mono fun _ hi => hi.symm))
  have hs : Tendsto (sampled Y) (F ×ˢ 𝓝 e) (𝓝 ((0:ℝ),p,e)) :=
    (ht.fst_nhds.comp tendsto_fst).prodMk_nhds
      ((ht.snd_nhds.fst_nhds.comp tendsto_fst).prodMk_nhds tendsto_snd)
  constructor
  · filter_upwards [s₀.far_phase zero_le_one q,s₀.pos,s₀.tilt.eventually (lt_mem_nhds zero_lt_two)]
      with i hb hp hα
    exact mul_pos ((div_pos_iff_of_pos_right hp).mp hα) (sub_pos.mpr hb)
  filter_upwards [hs.eventually (j.sign (p := p) rfl rfl rfl),
    hs.eventually (j.outer p rfl rfl rfl rfl rfl),restore hz,
    tendsto_fst.eventually (hz.laws hc s₀.pos)] with y hi hh hu hr hm ho
  have he : h.enabled (sampled Y y) :=
    ⟨hu.1,show h.live (zoom (sampled Y y)) by rw [hu.2];exact hm⟩
  have hl := hi he
  rw [show UpperArc.field c (sampled Y y) = P y.1 from hr.2.2.1,Patch.height,Patch.focus,hu.2] at hl
  obtain ⟨a,ha,ha'⟩ := hl ho
  rw [Patch.level,ha']
  exact mul_neg_of_pos_of_neg ha (hh he)

end Test
end CrossZero.UpperArc.Double
