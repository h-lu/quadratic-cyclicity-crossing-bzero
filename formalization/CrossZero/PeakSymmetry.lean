module

public import CrossZero.PeakNumerator

@[expose] public section

/-! Symmetry of the extended functions used in the numerator,
including labels on the far side of a slow obstruction. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Peak
open Horizontal Saddle
variable {a c v : ℝ} {K : Set BasePoint} {J N : ℕ}
  {b : Chart K (8+1)} {w : Weight b (N+1)} {x : Family}
variable {p : Settings} {z : Zoom}

variable {f : Shot w c v a J} {g : Shot w c v (-a) J}

namespace Match
variable (h : Match f g) (ha : a = 0)
include h ha

lemma L_eq : f.L = g.L := by
  obtain ⟨hs,hA,hp⟩ := h ha
  unfold Shot.L Frame.weight
  rw [hs,hA,hp]

lemma U_eq : f.U = g.U := by
  obtain ⟨_,hA,hp⟩ := h ha
  unfold Shot.U
  rw [hA,hp,h.L_eq ha]

lemma pow_eq : f.powZ = g.powZ := by unfold Shot.powZ Frame.weight;rw [(h ha).2.2]
lemma unit_eq : f.unit = g.unit := by unfold Shot.unit;rw [h.U_eq ha]
lemma log_eq : f.logUnit = g.logUnit := by unfold Shot.logUnit;rw [h.U_eq ha]

lemma delta_eq : f.delta = g.delta := by
  unfold Shot.delta Shot.change Shot.increment
  rw [(h ha).2.2,h.log_eq ha]

lemma shift_eq : f.shift = g.shift := by
  unfold Shot.shift Shot.mark Shot.lift
  rw [(h ha).1,(h ha).2.1,h.pow_eq ha]

lemma endpoint_eq : f.endpoint = g.endpoint := by
  unfold Shot.endpoint Shot.starY
  rw [(h ha).1]

lemma equal (hz : revZ z = z) :
    W f g z = 0 ∧ mixed f g z = 0 ∧ coeffR f g z = coeffL f g z ∧
      g.endpoint (revZ z) = f.endpoint z := by
  have hw : W f g z = 0 := by rw [W,hz,h.delta_eq ha,sub_self]
  simp only [hw,mixed,coeffR,coeffL,hz,h.unit_eq ha,h.shift_eq ha,h.endpoint_eq ha,
    sub_self,mul_zero,zero_mul,add_zero,_root_.sub_zero,and_self]

end Match

lemma revZ_fixed (hr : z.2.1.a = 0) (hb : z.2.1.b = 0) (hd : z.2.1.δ = 0) : revZ z = z := by
  have he : z.2.1.flip = z.2.1 := by
    have h : z.2.1.flip = ((z.2.1.m,z.2.1.a),(z.2.1.k,z.2.1.b),(z.2.1.g,z.2.1.δ)) := by
      simp [Settings.flip,hr,hb,hd]
    exact h
  rw [revZ,swap,he]

end CrossZero.UpperArc.Peak
