module

public import CrossZero.CuspRetain

@[expose] public section

/-! The difference of the actual two weighted derivatives is continuous
through a stop. On the open domain it has the sign of the log ratio. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Cusp
open Horizontal UpperArc Realization
variable {K : Set BasePoint} {N n : ℕ} {b : Chart K (n+1)} {W : Weight b (N+1)}
  {p : Settings} {c a k v r θ t y l : ℝ} {z : Zoom} {x : Foot}
  {ι : Type*} {F : Filter ι} {Z : ι → Zoom} {T : ι → ℝ}
variable {U : Ultrafilter Record} {V : Record → Ultrafilter Record}
  {w : Record} {I : Filter Record} {A : Record → Zoom} {M : ℝ}

variable {Y R S G H : Foot → ℝ}

structure Probe (W : Weight b (N+1)) (c v : ℝ) (Y R S G H : Foot → ℝ) (z : Zoom) : Prop where
  left : ClearPath b c ((zoom z).1,Y (zoom z)) ↔ 0 < flux W c v Y S (zoom z)
  right : ClearPath b c ((zoom z).1.flip,R (UpperArc.swap (zoom z))) ↔
    0 < flux W c v R G (UpperArc.swap (zoom z))
  test_c : ContinuousAt (signTest W c v Y R S G) (zoom z)
  domain : (UpperArc.field c z).openTurn (H (zoom z)) ↔
    (ClearPath b c ((zoom z).1,Y (zoom z)) ∧
      ClearPath b c ((zoom z).1.flip,R (UpperArc.swap (zoom z))))
  sign : (UpperArc.field c z).openTurn (H (zoom z)) →
    (0 ≤ (UpperArc.field c z).D 1 (H (zoom z)) ↔ 0 ≤ signTest W c v Y R S G (zoom z)) ∧
    ((UpperArc.field c z).D 1 (H (zoom z)) = 0 ↔ signTest W c v Y R S G (zoom z) = 0)

lemma probe_of_inlets (hi : Inlet W c v ((zoom z).1,Y (zoom z)))
    (hj : Inlet W c v ((zoom z).1.flip,R (UpperArc.swap (zoom z))))
    (hY : ContinuousAt Y (zoom z)) (hR : ContinuousAt R (UpperArc.swap (zoom z)))
    (hS : ContinuousAt S (zoom z)) (hG : ContinuousAt G (UpperArc.swap (zoom z)))
    (hs : 0 < S (zoom z)) (hg : 0 < G (UpperArc.swap (zoom z)))
    (ht : (UpperArc.field c z).openTurn (H (zoom z)) ↔
      (ClearPath b c ((zoom z).1,Y (zoom z)) ∧
        ClearPath b c ((zoom z).1.flip,R (UpperArc.swap (zoom z)))))
    (he : (UpperArc.field c z).openTurn (H (zoom z)) →
      (UpperArc.field c z).D 1 (H (zoom z)) =
      lowerJ W c v 1 R (UpperArc.swap (zoom z))-lowerJ W c v 1 Y (zoom z)+
        1*(Real.log (S (zoom z))-Real.log (G (UpperArc.swap (zoom z))))) :
    Probe W c v Y R S G H z := by
  have hr := flux_c (x := UpperArc.swap (zoom z)) hj hR hG
  refine ⟨(flux_pos hi hs).symm,(flux_pos (x := UpperArc.swap (zoom z)) hj hg).symm,
    (flux_c hi hY hS).sub (hr.comp (f := UpperArc.swap) (swap_c (r := 1)).continuous.continuousAt),
    ht,fun ho => ?_⟩
  obtain ⟨hl,hg'⟩ := ht.mp ho
  exact test_log hs hg (hi.iff_dot.mp hl) (hj.iff_dot.mp hg') (he ho)

namespace Probe
variable (s : Probe W c v Y R S G H z)
include s

lemma at_zero (he : signTest W c v Y R S G (zoom z) = 0)
    (h : ClearPath b c ((zoom z).1,Y (zoom z)) ∨
      ClearPath b c ((zoom z).1.flip,R (UpperArc.swap (zoom z)))) :
    (UpperArc.field c z).openTurn (H (zoom z)) := by
  rw [s.domain,s.left,s.right]
  rw [s.left,s.right] at h
  rw [signTest,sub_eq_zero] at he
  rw [he] at h ⊢
  exact ⟨or_self_iff.mp h,or_self_iff.mp h⟩

lemma early (he : 0 ≤ signTest W c v Y R S G (zoom z))
    (hr : ClearPath b c ((zoom z).1.flip,R (UpperArc.swap (zoom z)))) :
    (UpperArc.field c z).openTurn (H (zoom z)) ∧ 0 ≤ (UpperArc.field c z).D 1 (H (zoom z)) := by
  have hl := s.left.mpr ((s.right.mp hr).trans_le (sub_nonneg.mp he))
  have ho := s.domain.mpr ⟨hl,hr⟩
  exact ⟨ho,(s.sign ho).1.mpr he⟩

end Probe
end CrossZero.Cusp
