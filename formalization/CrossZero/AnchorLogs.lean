module

public import CrossZero.AnchorCosts

@[expose] public section

/-! The gap of the two powers has a strict positive limit. The
unscaled logarithmic term is nonnegative near the reference end,
and the scaled correction tends to zero on the inward test family. -/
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

def moderate (c : ℝ) (F : Filter ι) (Z : ι → Zoom) :=
  Tendsto (fun i => scaleD c (Z i)*Real.log (Z i).2.2) F (𝓝 0)

def shiftCost (f : Shot w c v 1 J) (g : Shot w c v (-1) J) (z : Zoom) :=
  scaleD c z*(f.logUnit (zoom z)-g.logUnit (UpperArc.swap (zoom z)))
def timeCost (f : Shot w c v 1 J) (g : Shot w c v (-1) J) (z : Zoom) :=
  scaleD c z*(gapZ f g z*Peak.Z J z.2.2)

lemma scaled_eq (h₀ : Both f g (zoom z)) :
    scaledD f z = right g z - left f z + shiftCost f g z + timeCost f g z := by
  rw [actual h₀,shiftCost,timeCost,mul_add,add_comm (scaleD c z * (gapZ f g z * _)),
    ← add_assoc]

namespace Approach
variable (e : Approach F Z (face β))
include e

lemma small (c : ℝ) : Tendsto (scaleD c ∘ Z) F (𝓝 0) := by
  simpa only [scaleD,mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] using!
    ((scaleD_c c (s := 1)).continuous.tendsto _).comp e.lim

lemma gap (f : Shot w c v 1 J) (g : Shot w c v (-1) J) :
    Tendsto (gapZ f g ∘ Z) F (𝓝 (uR+uL)) := by
  have ht := e.coord.fst_nhds
  have hh := (g.u.expo_c.continuousAt.tendsto.comp ((swap_t 1).comp e.coord).fst_nhds).sub
    (f.u.expo_c.continuousAt.tendsto.comp ht)
  have he : Peak.gap f g (ref 1) = uR+uL := by
    rw [(gap_exact f g).self_of_nhds,f.multiplier₀]
    simp only [drag,Peak.b,Peak.d,Peak.B,ref,atLimit,Settings.a,Settings.m,Settings.δ,
      zero_mul,mul_zero,zero_div,add_zero,_root_.sub_zero,zero_pow (by decide : (3:ℕ) ≠ 0),one_mul]
    rfl
  rw [← he,Peak.gap,flip_ref];exact hh

lemma shift (f : Shot w c v 1 J) (g : Shot w c v (-1) J) :
    Tendsto (shiftCost f g ∘ Z) F (𝓝 0) := by
  have hh := (e.small c).mul ((f.logUnit_c.continuousAt.tendsto.comp e.coord).sub
    (g.logUnit_c.continuousAt.tendsto.comp ((swap_t 1).comp e.coord)))
  rw [zero_mul] at hh
  exact hh

lemma nonneg (f : Shot w c v 1 J) (g : Shot w c v (-1) J) :
    ∀ᶠ i in F, 0 ≤ timeCost f g (Z i) := by
  filter_upwards [(e.gap f g).eventually (lt_mem_nhds (add_pos R_pos L_pos)),e.point,
    e.lim.snd_nhds.snd_nhds.eventually (gt_mem_nhds zero_lt_one)] with i hg hi hu
  exact mul_nonneg (sq_nonneg _) (mul_nonneg (le_of_lt hg)
    (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (Nat.cast_nonneg _))
      (Real.log_nonpos hi.2.2.le hu.le)))

lemma time (f : Shot w c v 1 J) (g : Shot w c v (-1) J) (hm : moderate c F Z) :
    Tendsto (timeCost f g ∘ Z) F (𝓝 0) := by
  have hh := (Tendsto.mul hm (e.gap f g)).mul_const (-(J:ℝ))
  rw [zero_mul,zero_mul] at hh
  exact hh.congr fun i => by simp only [Function.comp_apply,timeCost,Peak.Z];ring

lemma comparison (f : Shot w c v 1 J) (g : Shot w c v (-1) J)
    (hM : Fits B₀ 1 (-1)) (hβ : β ∈ domain) (hm : moderate c F Z) :
    Tendsto (scaledD f ∘ Z) F (𝓝 (difference β)) := by
  have hh := ((((e.right_cost g hM hβ.1).2.sub (e.left_cost f hM hβ.2).2).add
    (e.shift f g)).add (e.time f g hm))
  rw [add_zero,add_zero] at hh
  exact hh.congr' ((e.both f g hM hβ).mono fun _ hi => (scaled_eq hi).symm)

end Approach
end CrossZero.Cusp.Anchor
