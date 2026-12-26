module

public import CrossZero.DoubleDrift

@[expose] public section

/-! A local comparison in either coordinate. The numerator can be
divided by a positive factor on the physical domain, for instance
by a radial coordinate that tends to zero. -/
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

structure Test (h : Patch d b v e) (f : Leg w c v 2) where
  station : Station w c v (-2) 1
  shared : h.shared
  admitted : h.admission
  form : Zoom → ℝ
  normalize : ∀ p : Settings, p.δ = 0 → p.k = 1 → p.a = 2 →
    ∀ᶠ z in 𝓝 ((0:ℝ),p,e), h.enabled z → ∃ q > 0, h.numerator f z = q * form z
  outer : ∀ p : Settings, p.δ = 0 → p.k = 1 → p.a = 2 → p.m = 0 → p.g = 1 →
    ∀ᶠ z in 𝓝 ((0:ℝ),p,e), h.enabled z → form z < 0
  shape : Shape (form ∘ position c e)

namespace Test
variable (j : Test h f)

lemma sign (hd : p.δ = 0) (hk : p.k = 1) (ha : p.a = 2) :
    ∀ᶠ z in 𝓝 ((0:ℝ),p,e), h.enabled z → (UpperArc.field c z).openTurn (h.height z) →
      ∃ a > 0, deriv ((UpperArc.field c z).D 1) (h.height z) = a * j.form z := by
  filter_upwards [h.sign f j.station hd hk ha,j.normalize p hd hk ha] with z hz hh he ho
  obtain ⟨b,hb,hb'⟩ := hz he ho
  obtain ⟨q,hq,hq'⟩ := hh he
  exact ⟨b*q,mul_pos hb hq,by rw [hb',hq',mul_assoc]⟩

def zeroing (x : Data) : Data := (((x.1.1.1,0),0),0)
def slice0 (c e : ℝ) (x : Data) : Slice :=
  ((x.1.1.1.1.1,e+x.1.1.1.1.2), (phase c (zeroing x)).1.1.1.2)

lemma slice_t (c e G A : ℝ) :
    Tendsto (slice0 c e) (𝓝 (originD 0 G A)) (𝓝 (Patch.centerPt e)) := by
  have ht : Tendsto zeroing (𝓝 (originD 0 G A)) (𝓝 (originD 0 0 0)) :=
    (show ContinuousAt zeroing (originD 0 G A) by unfold zeroing;fun_prop)
  have hf := (phase_c c 0 0 1).continuousAt.tendsto
  rw [phase0] at hf
  have hh := (hf.comp ht).fst_nhds.fst_nhds.fst_nhds.snd_nhds
  have hu : Tendsto (fun x : Data => (x.1.1.1.1.1,e+x.1.1.1.1.2))
      (𝓝 (originD 0 G A)) (𝓝 (basePt 1 e)) := by
    simpa [originD,Center.origin,basePt] using (show ContinuousAt
      (fun x : Data => (x.1.1.1.1.1,e+x.1.1.1.1.2)) (originD 0 G A) by fun_prop).tendsto
  exact hu.prodMk_nhds hh

lemma zero_t (c e G A : ℝ) :
    Tendsto (fun x => position c e (zeroing x)) (𝓝 (originD 0 G A))
      (𝓝 ((0:ℝ),profile 2 1 0 0,e)) :=
  (position_t c e 0 0).comp (show Tendsto zeroing (𝓝 (originD 0 G A)) (𝓝 (originD 0 0 0)) from
    (show ContinuousAt zeroing (originD 0 G A) by unfold zeroing;fun_prop))

lemma zero_axis (c e : ℝ) (x : Data) :
    zoom (position c e (zeroing x)) = Center.axis c (slice0 c e x) := by
  change zoom (normalized c (slice0 c e x).1 (slice0 c e x).2 0 0 0) = _
  rw [raw_eq,mul_zero,mul_zero];rfl

lemma same_axis (c e G A : ℝ) : ∀ᶠ x in 𝓝 (originD 0 G A),
    Same c (Patch.focus (position c e x)).1 (Patch.focus (position c e (zeroing x))).1 := by
  have ht : Tendsto zeroing (𝓝 (originD 0 G A)) (𝓝 (originD 0 0 0)) :=
    (show ContinuousAt zeroing (originD 0 G A) by unfold zeroing;fun_prop)
  filter_upwards [factor_pos c G A,ht.eventually (factor_pos c 0 0)] with x hx hz
  exact ⟨rfl,(position_angle hx e).trans (position_angle hz e).symm⟩

lemma preserve (hs : h.shared) (G A : ℝ) : ∀ᶠ x in 𝓝 (originD 0 G A),
    h.enabled (position c e x) → h.enabled (position c e (zeroing x)) := by
  have hp := (Patch.focus_c (n := 1)).continuous.tendsto ((0:ℝ),profile 2 1 G A,e)
  have hq := (Patch.focus_c (n := 1)).continuous.tendsto ((0:ℝ),profile 2 1 0 0,e)
  rw [Patch.focus0 rfl rfl rfl] at hp hq
  have hi := (hp.comp (position_t c e G A)).prodMk_nhds (hq.comp (zero_t c e G A)).fst_nhds
  filter_upwards [hi.eventually hs,same_axis c e G A] with x hx hh he
  exact ⟨he.1,he.2.1,hx hh he.2.2⟩

end Test
end CrossZero.UpperArc.Double
