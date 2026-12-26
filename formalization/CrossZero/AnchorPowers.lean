module

public import CrossZero.AnchorInterior

@[expose] public section

/-! Extract the smaller power from the two non-clock terms. A
strict gap makes the quotient of the right and left powers vanish. -/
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

def quotient (f : Shot w c v 1 J) (g : Shot w c v (-1) J) (z : Zoom) :=
  z.2.2^((J:ℝ)*gapZ f g z)

def peakTerm (f : Shot w c v 1 J) (g : Shot w c v (-1) J) (z : Zoom) :=
  Peak.W f g z * g.reduced (revZ z)*f.reduced z

def powerTerm (f : Shot w c v 1 J) (g : Shot w c v (-1) J) (z : Zoom) :=
  f.unit z*g.reduced (revZ z) - quotient f g z*g.unit (revZ z)*f.reduced z

lemma pow_eq (f : Shot w c v a J) (ht : 0 < z.2.2) :
    f.powZ z = z.2.2^((J:ℝ)*exponent f z) := by
  rw [Shot.powZ,Frame.weight,show (zoom z).2 = z.2.2 from rfl,max_eq_left ht.le];rfl

lemma quotient_eq (f : Shot w c v 1 J) (g : Shot w c v (-1) J) (ht : 0 < z.2.2) :
    g.powZ (revZ z) = f.powZ z*quotient f g z := by
  rw [pow_eq g (z := revZ z) ht,pow_eq f ht,quotient,gapZ_eq,
    show (revZ z).2.2 = z.2.2 from rfl,← Real.rpow_add ht]
  congr 1
  ring

lemma num_eq (f : Shot w c v 1 J) (g : Shot w c v (-1) J) (ht : 0 < z.2.2) :
    numerator f g z = scaleD c z*peakTerm f g z-f.powZ z*powerTerm f g z := by
  rw [Peak.numerator,quotient_eq f g ht,peakTerm,powerTerm];ring

def powerAt (f : Shot w c v 1 J) := (J:ℝ)*f.u.expo (ref 1)

lemma power_gt (f : Shot w c v 1 J) : 1 < powerAt f := by
  have hJ : (1:ℝ) ≤ J := by exact_mod_cast f.power
  rw [powerAt,f.u.expo0]
  have hh := div_pos (pos_pos (-1)) (pos_pos 1)
  exact one_lt_mul_of_le_of_lt hJ (lt_add_of_pos_right _ hh)

namespace Approach
variable (e : Approach F Z (face β))
include e

lemma exp_limit (f : Shot w c v 1 J) :
    Tendsto (fun i => (J:ℝ)*exponent f (Z i)) F (𝓝 (powerAt f)) :=
  (f.u.expo_c.continuousAt.tendsto.comp e.coord.fst_nhds).const_mul _

lemma quotient_limit (f : Shot w c v 1 J) (g : Shot w c v (-1) J) :
    Tendsto (quotient f g ∘ Z) F (𝓝 0) := by
  have hp : 0 < (J:ℝ)*(uR+uL) :=
    mul_pos (by exact_mod_cast f.power) (add_pos R_pos L_pos)
  have ht := e.lim.snd_nhds.snd_nhds.rpow ((e.gap f g).const_mul (J:ℝ)) (Or.inr hp)
  rw [Real.zero_rpow hp.ne'] at ht
  exact ht

lemma W_limit [NeBot F] (f : Shot w c v 1 J) (g : Shot w c v (-1) J) :
    Tendsto (Peak.W f g ∘ Z) F (𝓝 (uR+uL)) := by
  have ht : Tendsto (fun i => atTime (Z i) 0) F (𝓝 (0,face β,0)) :=
    e.lim.fst_nhds.prodMk_nhds (e.lim.snd_nhds.fst_nhds.prodMk_nhds tendsto_const_nhds)
  have hc := (W_c (p := face β) rfl rfl f g).continuousAt
  have hh : Tendsto (fun i => Peak.W f g (atTime (Z i) 0)) F (𝓝 (uR+uL)) :=
    (e.gap f g).congr fun _ => (W_at f g _).symm
  rw [← tendsto_nhds_unique (hc.tendsto.comp ht) hh]
  exact hc.tendsto.comp e.lim

end Approach
end CrossZero.Cusp.Anchor
