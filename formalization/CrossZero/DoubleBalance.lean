module

public import CrossZero.DoubleZero

@[expose] public section

/-! Fix both drift corrections before moving in the physical
interval. The inverse angular rescaling is independent of the cut. -/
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

include j in
lemma balance (ht : Tendsto X F (𝓝 (originD 0 G A)))
    (hr : ∀ᶠ i in F, 0 < rad (X i).1)
    (hd : ∀ᶠ i in F, 0 < (UpperArc.field c (chartZ c (X i))).phaseDefect ∧
      |(X i).2| ≤ (UpperArc.field c (chartZ c (X i))).phaseDefect) :
    ∃ R : ι → ℝ → ℝ, ∀ᶠ y in F ×ˢ 𝓝 e, deriv (R y.1) y.2 < 0 ∧
      let z := atTime (chartZ c (X y.1)) y.2
      h.enabled z → (UpperArc.field c z).openTurn (h.height z) →
      ∃ q < 0, deriv ((UpperArc.field c z).D 1) (h.height z) =
        q*((X y.1).1.2+(X y.1).1.1.2*R y.1 y.2) := by
  obtain ⟨a,b,h₁,h₂,he⟩ := Equator.absorb f.station.exit.scale
    (a := 2) (k := 1) (G := G) (A := A) ht hr hd
  let k (i : ι) : Pole.Input := (unphase c (X i),a i,(X i).1.1.1.2*b i)
  have ha : Tendsto (fun i => (X i).1.1.1.2) F (𝓝 2) :=
    ht.fst_nhds.fst_nhds.fst_nhds.snd_nhds
  have hk : Tendsto k F (𝓝 (Pole.base 2 G A)) :=
    ((unphase_t c G A).comp ht).prodMk_nhds
      (h₁.prodMk_nhds (by simpa only [mul_zero] using ha.mul h₂))
  have hy : Tendsto (fun y : ι × ℝ => (k y.1,y.2-e)) (F ×ˢ 𝓝 e) (𝓝 (Pole.start 2 G A)) :=
    (hk.comp tendsto_fst).prodMk_nhds (by simpa using
      (show Tendsto (@Prod.snd ι ℝ) (F ×ˢ 𝓝 e) (𝓝 e) from tendsto_snd).sub_const e)
  let S (i : ι) (t : ℝ) := compare (j.form ∘ position c e) (k i,t)
  refine ⟨fun i t => S i (t-e),?_⟩
  filter_upwards [hy.eventually (j.oriented G A),tendsto_fst.eventually he,
    tendsto_fst.eventually (ht.eventually (factor_pos c G A))] with y hh hδ hu
  have hs : Pole.Small (k y.1) := by
    change (X y.1).2 = (X y.1).1.2*a y.1 + (X y.1).1.1.2*((X y.1).1.1.1.2*b y.1)
    rw [hδ,coef]
    ring
  have hx : position c e (Pole.sample (k y.1,y.2-e)).1 = atTime (chartZ c (X y.1)) y.2 := by
    change position c e (adjustTime (unphase c (X y.1)) (y.2-e)) = _
    rw [position_time,position_unphase _ _ hu,add_sub_cancel]
    rfl
  have hm := hh.2 hs
  simp only [hx] at hm
  refine ⟨?_,hm⟩
  have hn : deriv (S y.1) (y.2-e) < 0 := hh.1
  have hd := (differentiableAt_of_deriv_ne_zero hn.ne).hasDerivAt
  change deriv (S y.1 ∘ fun t => t-e) y.2 < 0
  rw [(hd.comp y.2 ((hasDerivAt_id' y.2).sub_const e)).deriv,mul_one]
  exact hn

end Test
end CrossZero.UpperArc.Double
