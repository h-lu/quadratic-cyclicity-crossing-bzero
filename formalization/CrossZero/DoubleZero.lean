module

public import CrossZero.DoubleTest
public import CrossZero.EquatorBalance

@[expose] public section

/-! The constant term of the three divisions vanishes on the
physical sheet where it is used. This is an identity of actual
first returns, checked at the same angular coordinate. -/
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

lemma vanishing (G A : ℝ) :
    ∀ᶠ x in 𝓝 (originD 0 G A), h.enabled (position c e x) →
      Pole.rest (j.form ∘ position c e) x = 0 := by
  have ht := slice_t c e G A
  have hi := (Patch.axis_to c e).comp ht
  have hj := (zero_t c e G A).eventually (j.sign (p := profile 2 1 0 0) rfl rfl rfl)
  filter_upwards [preserve j.shared G A,ht.eventually j.admitted,
    hi.eventually (h.gates f j.station),ht.eventually (h.central f j.station),hj]
    with x he hp hg hs hz hm
  let y := Center.axis c (slice0 c e x)
  have hy : zoom (position c e (zeroing x)) = y := zero_axis _ _ _
  have hi' := he hm
  have ha : h.live y := by
    rw [← hy];exact hi'.2
  have h₁ := hp ha
  obtain ⟨a,ha',h₂⟩ := hz hi' (by
    rw [← actual_zoom,Patch.height,Patch.focus,hy]
    exact ((hg ha).1.open_iff (hg ha).2.2).mp h₁)
  have hh : h.height (position c e (zeroing x)) = h.level y := by
    rw [Patch.height,Patch.focus,hy];rfl
  rw [← actual_zoom,hy,hh,((hs ha h₁).2 1).deriv_eq,deriv_const] at h₂
  exact (mul_eq_zero.mp h₂.symm).resolve_left ha'.ne'

lemma adjusted (G A : ℝ) : ∀ᶠ y in 𝓝 (Pole.start 2 G A),
    deriv (fun t => compare (j.form ∘ position c e) (y.1,t)) y.2 < 0 ∧
      (Pole.Small y.1 → h.enabled (position c e (Pole.sample y).1) →
        ∃ q < 0, j.form (position c e (Pole.sample y).1) =
          q*(y.1.1.1.2+y.1.1.1.1.2*compare (j.form ∘ position c e) y)) := by
  have ht : Tendsto (fun y => (Pole.sample y).1) (𝓝 (Pole.start 2 G A))
      (𝓝 (originD 0 G A)) := (Pole.sample_c (q := 1)).continuous.continuousAt.fst
  filter_upwards [ht.eventually (j.vanishing G A),j.shape.monotone G A] with y hh he
  exact ⟨he.1,fun hs hm => he.2 hs (hh hm)⟩

lemma oriented (G A : ℝ) : ∀ᶠ y in 𝓝 (Pole.start 2 G A),
    deriv (fun t => compare (j.form ∘ position c e) (y.1,t)) y.2 < 0 ∧
      (Pole.Small y.1 →
        let z := position c e (Pole.sample y).1
        h.enabled z → (UpperArc.field c z).openTurn (h.height z) →
        ∃ q < 0, deriv ((UpperArc.field c z).D 1) (h.height z) =
          q*(y.1.1.1.2+y.1.1.1.1.2*compare (j.form ∘ position c e) y)) := by
  have ht : Tendsto (fun y => (Pole.sample y).1) (𝓝 (Pole.start 2 G A))
      (𝓝 (originD 0 G A)) := (Pole.sample_c (q := 1)).continuous.continuousAt.fst
  have hs := ((position_t c e G A).comp ht).eventually
    (j.sign (p := profile 2 1 G A) rfl rfl rfl)
  filter_upwards [j.adjusted G A,hs] with y he hu
  refine ⟨he.1,fun ha hm ho => ?_⟩
  obtain ⟨q,hq,hq'⟩ := he.2 ha hm
  obtain ⟨p,hp,hp'⟩ := hu hm ho
  exact ⟨_,mul_neg_of_pos_of_neg hp hq,hp'.trans
    ((congrArg (p*·) hq').trans (mul_assoc _ _ _).symm)⟩

end Test
end CrossZero.UpperArc.Double
