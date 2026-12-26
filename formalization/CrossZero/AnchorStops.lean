module

public import CrossZero.AnchorLogs

@[expose] public section

/-! A vanishing right speed is excluded at the triple turn. For
a vanishing left speed one needs only an earlier, moderately high turn
with nonnegative comparison in the very same field. -/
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

lemma incompatible [NeBot F] {Y R : ι → ℝ} {d : ℝ} (hy : Tendsto Y F (𝓝 d))
    (hr : Tendsto R F atTop) (he : ∀ᶠ i in F, R i ≤ Y i) : False := by
  obtain ⟨i,hl,hg,hh⟩ := ((hy.eventually (gt_mem_nhds (lt_add_one d))).and
    ((hr.eventually (eventually_ge_atTop _)).and he)).exists
  exact hl.not_ge (hg.trans hh)

namespace Approach
variable [NeBot F] (e : Approach F Z (face β))
include e

lemma right_clear (hM : Fits B₀ 1 (-1)) (hs : b.Slow c)
    (ho : ∀ᶠ i in F, Both f g (zoom (Z i))) (hd : ∀ᶠ i in F, scaledD f (Z i) = 0) :
    -uR < β := by
  by_contra! hb
  have hl := (e.left_cost f hM (hb.trans_lt ((neg_neg_of_pos R_pos).trans L_pos))).2
  have hg : pos (-(face β).flip.a) ≤ (face β).flip.b := by
    rw [Settings.flip_a,neg_neg];exact le_neg.mpr hb
  have hr := e.flip.obstructed g hs (ho.mono fun i hi => by
    rw [Function.comp_apply,revZ_zoom];exact hi.right.openAt) hg rfl
  apply incompatible (hl.sub (e.shift f g)) hr
  filter_upwards [ho,hd,e.nonneg f g] with i hi he hh
  rw [scaled_eq hi] at he
  change right g (Z i) ≤ left f (Z i) - shiftCost f g (Z i)
  linarith only [he,hh]

lemma left_clear (hM : Fits B₀ 1 (-1)) (hs : b.Slow c)
    (ho : ∀ᶠ i in F, Both f g (zoom (Z i))) (hd : ∀ᶠ i in F, 0 ≤ scaledD f (Z i))
    (hm : moderate c F Z) : β < uL := by
  by_contra! hb
  have hr := (e.right_cost g hM (((neg_neg_of_pos R_pos).trans L_pos).trans_le hb)).2
  have hl := e.obstructed f hs (ho.mono fun _ hi => hi.left.openAt) hb rfl
  apply incompatible ((hr.add (e.shift f g)).add (e.time f g hm)) hl
  filter_upwards [ho,hd] with i hi he
  rw [scaled_eq hi] at he
  change left f (Z i) ≤ right g (Z i) + shiftCost f g (Z i) + timeCost f g (Z i)
  linarith only [he]

end Approach
end CrossZero.Cusp.Anchor
