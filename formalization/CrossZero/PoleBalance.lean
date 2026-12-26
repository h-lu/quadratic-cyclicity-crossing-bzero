module

public import CrossZero.PoleMonotone
public import CrossZero.EquatorBalance

@[expose] public section

/-! The two scalar drift corrections are fixed for each field.
The signed parameter here uses G, because the limiting tilt is positive. -/
noncomputable section
open Set Filter Topology Real
open scoped ContDiff
namespace CrossZero.UpperArc.Pole
open Horizontal Equator
open Saddle hiding ref tip
open Peak (turnY turnY_c)
variable {a c v M s l : ℝ} {K : Set BasePoint} {N J : ℕ}
    {b : Chart K (8+1)} {w : Weight b (N+1)} {p : Settings} {x : Family}
variable (f : Leg w c v a) (g : Shot w c v (-a) l J)
variable {z : Zoom}
open Center Fiber
open Peak (atTime adjustTime Inside)
variable {G A m n : ℝ}
variable {ι : Type*} {F : Filter ι} {X : ι → Data}

theorem decompose (ht : Tendsto X F (𝓝 (origin a 1 0 G A,0)))
    (hr : ∀ᶠ i in F, 0 < rad (X i).1)
    (hd : ∀ᶠ i in F, 0 < (field c (chartZ c (X i))).phaseDefect ∧
      |(X i).2| ≤ (field c (chartZ c (X i))).phaseDefect) :
    ∃ R : ι → ℝ → ℝ, ∀ᶠ y in Inside F, deriv (R y.1) y.2 < 0 ∧
      ∃ e < 0, comparison f g (atTime (chartZ c (X y.1)) y.2) =
        e*((X y.1).1.2 + (X y.1).1.1.2 * R y.1 y.2) := by
  obtain ⟨d,e,h₁,h₂,he⟩ := Equator.absorb f.station.exit.scale ht hr hd
  let j (i : ι) : Input := (X i,d i,(X i).1.1.1.2*e i)
  have ha : Tendsto (fun i => (X i).1.1.1.2) F (𝓝 a) :=
    ht.fst_nhds.fst_nhds.fst_nhds.snd_nhds
  have hj : Tendsto j F (𝓝 (base a G A)) :=
    ht.prodMk_nhds (h₁.prodMk_nhds (by simpa only [mul_zero] using ha.mul h₂))
  have hy : Tendsto (fun y : ι × ℝ => (j y.1,y.2)) (Inside F) (𝓝 (start a G A)) :=
    ((hj.comp tendsto_fst).prodMk_nhds tendsto_snd).mono_left Peak.inside_le
  refine ⟨fun i t => ratio f g (j i,t),?_⟩
  filter_upwards [hy.eventually (monotone f g G A),
    tendsto_fst.eventually he,tendsto_fst.eventually hr,Peak.inside_time] with y hh hδ hx hs
  apply hh hx hs
  change (X y.1).2 = (X y.1).1.2*d y.1 + (X y.1).1.1.2*((X y.1).1.1.1.2*e y.1)
  rw [hδ,coef]
  ring

end CrossZero.UpperArc.Pole
