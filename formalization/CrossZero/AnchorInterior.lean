module

public import CrossZero.AnchorCut

@[expose] public section

/-! All possible reference cusp limits have strict margins in both
lower quadratics. This holds before the scale of the time is known. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Cusp.Anchor
open Horizontal UpperArc UpperArc.Peak
open Transition (uL uR L_pos R_pos μ)
variable {β γ h s t l u δ ε M : ℝ} {p : Settings} {z : Zoom}
  {ι : Type*} {F : Filter ι} {Z : ι → Zoom} {T H B D : ι → ℝ}
variable {B₀ : ℝ} {N J : ℕ} {b : Chart (outer B₀) (8+1)} {w : Weight b (N+1)}
  {c v a : ℝ} {f : Shot w c v 1 J} {g : Shot w c v (-1) J}

structure Candidates (f : Shot w c v 1 J) (g : Shot w c v (-1) J)
    (F : Filter ι) (Z : ι → Zoom) (β : ℝ) : Prop extends Approach F Z (face β) where
  live : ∀ᶠ i in F, Both f g (zoom (Z i))
  zero : ∀ᶠ i in F, scaledD f (Z i) = 0
  num : ∀ᶠ i in F, numerator f g (Z i) = 0
  prior : ∃ M, ∀ᶠ i in F, Before M (UpperArc.field c (Z i)) (f.top (zoom (Z i)))

namespace Candidates
variable (e : Candidates f g F Z β)
include e

lemma earlier_open : ∀ᶠ i in F, Both f g (zoom (earlier c (Z i))) ∧
    0 ≤ scaledD f (earlier c (Z i)) := by
  obtain ⟨R,hr⟩ := e.prior
  obtain ⟨ε,hε,he⟩ := peak_band (p := face β) rfl rfl f g R
  have ht := (e.cut f.exit.scale).1.lim.snd_nhds.snd_nhds
  filter_upwards [e.lim.eventually he,e.live,hr,e.positive,e.point,ht.eventually
    (gt_mem_nhds hε)] with i hu hv hh hm hp hl
  have hq := lt_add_of_pos_right (Z i).2.2 (pow_pos (mul_pos f.exit.scale hp.1) 3)
  exact earlier_test (hu hm) hv hh ⟨hp.2.2.trans hq,hl⟩ hq

lemma interior [NeBot F] (hM : Fits B₀ 1 (-1)) (hs : b.Slow c) : β ∈ domain := by
  obtain ⟨h₁,h₂⟩ := e.cut f.exit.scale
  exact ⟨e.right_clear hM hs e.live e.zero,
    h₁.left_clear hM hs (e.earlier_open.mono fun _ hi => hi.1)
      (e.earlier_open.mono fun _ hi => hi.2) h₂⟩

end Candidates
end CrossZero.Cusp.Anchor
