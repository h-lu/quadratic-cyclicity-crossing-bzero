module

public import CrossZero.DriftArithmetic

@[expose] public section

/-! Relative flatness at every finite interior closing turn.
The conclusion is for the coefficients of the actual field and
the actual (unextended) zero at that height. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.UpperArc
open Horizontal
variable {N : ℕ} {v c a k T M : ℝ}
  {b : Chart (outer M) (2+1)} {w : Weight b (N+2)}

namespace Center
lemma relative (hM : Fits M a k) (f : Side w c v a k T) (g : Side w c v (-a) k T) :
    ∀ᶠ x in 𝓝 (atLimit a k,T), 0 < x.1.m → (x.1.actual c).passes (Q c x) →
      (x.1.actual c).f (Q c x) = 0 →
      |x.1.δ| ≤ (c*x.1.m)^N * (x.1.actual c).phaseDefect := by
  obtain ⟨R,hR,he⟩ := power f g
  have hg : ∀ᶠ x in 𝓝 (basePt k T,a), x.1 ∈ cone → R (axis c x) = 0 := by
    filter_upwards [vanish_axis hM f g] with x hx hm
    have hh := hx hm
    rw [he] at hh
    exact (mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ (show 0 < (axis c x).1.m from hm).ne')
  have hs : ∀ᶠ x in 𝓝 (atLimit a k,T), 0 < x.1.m → swap x = x → R x = 0 := by
    filter_upwards [vanish_symmetric f g] with x hx hm h
    have hh := hx hm h
    rw [he] at hh
    exact (mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ hm.ne')
  obtain ⟨U,V,W,hU,hV,hW,hf⟩ := factors hR hg hs
  obtain ⟨hc,hp⟩ := shift_c f g
  let L (x : Family) := shift b c x+x.1.m^(N+2)*W x
  have hl : ContinuousAt L (atLimit a k,T) :=
    hc.continuousAt.add ((continuousAt_fst.fst.fst.pow _).mul hW)
  have hl' : 0 < L (atLimit a k,T) := by simpa [L] using hp
  filter_upwards [drift_near f.exit.scale N hl hU hV hl',hf,split f g,both_near f g]
    with x hd h₁ h₂ h₃ hm ho hz
  apply hd hm
  rw [h₂ ((h₃ hm).1.mp ho),he,h₁ hm] at hz
  unfold L
  linear_combination hz

end Center

theorem finite_drift (a : ℝ) (h : Regular k T) (N : ℕ) :
    ∀ᶠ c in 𝓝[>] (0:ℝ), ∀ᶠ x in 𝓝 (atLimit a k,T), 0 < x.1.m →
      (x.1.actual c).passes (Q c x) → (x.1.actual c).f (Q c x) = 0 →
      |x.1.δ| ≤ (c*x.1.m)^N*(x.1.actual c).phaseDefect := by
  obtain ⟨M,hM,b,w,he⟩ := pair a h 2 (N+1)
  filter_upwards [he] with c hc
  obtain ⟨v,⟨f⟩,⟨g⟩⟩ := hc.exists
  exact Center.relative hM f g

theorem finite_drift_scaled (a : ℝ) (h : Regular k T) (N : ℕ) :
    ∀ᶠ c in 𝓝[>] (0:ℝ), ∀ᶠ x in 𝓝 (atLimit a k,T), 0 < x.1.m →
      (x.1.actual c).root (Q c x) →
      |(x.1.actual c).δ| ≤ (c*x.1.m)^N*(x.1.actual c).phaseDefect :=
  (finite_drift a h N).mono fun _ hc => hc.mono fun _ hx hm hr => hx hm hr.2.1 hr.2.2

end CrossZero.UpperArc
