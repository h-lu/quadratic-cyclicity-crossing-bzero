module

public import CrossZero.TwinBarrier

@[expose] public section

/-! Integrating the bracket derivative gives a signed linear
lower bound up to the possible endpoint zero. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.UpperArc.Twin
open Horizontal
variable {x : Data} {B : Data → ℝ} {c κ ε s y m : ℝ}

lemma rise (h : ∀ t ∈ Icc s y, ContDiffAt ℝ 3 B (level x t) ∧ m ≤ diff B (level x t))
    {t : ℝ} (ht : t ∈ Icc s y) : m*(y-t) ≤ B (level x y) - B (level x t) := by
  have hh : MonotoneOn (fun u => B (level x u)-m*u) (Icc s y) := by
    apply closed_monotone
    intro u hu
    obtain ⟨hc,hd⟩ := h u hu
    refine ⟨_,(diff_eq (n := 2) hc).sub ((hasDerivAt_id' u).const_mul m),?_⟩
    simpa using hd
  have hr := hh ht (right_mem_Icc.mpr (ht.1.trans ht.2)) ht.2
  linarith

def Dominates (B : Data → ℝ) (x : Data) (s y ε : ℝ) :=
  (∀ t ∈ Icc s y, ε*mag x*(y-t) ≤ B (level x t)) ∨
  (∀ t ∈ Icc s y, ε*mag x*(y-t) ≤ -B (level x t))

lemma control_interval (hκ : 0 < κ) (he : 0 < ε) (hy : y-s ≤ 1)
    (h : ∀ t ∈ Icc s y, Control c κ ε B (level x t))
    (hm : 0 < mag x) (ha : 0 ≤ tilt x) (hδ : |drift x| ≤ c*radius x*mag x)
    (hn : ¬(0 < tilt x ∧ 0 < B (level x y))) : Dominates B x s y ε := by
  have hi (t : ℝ) (ht : t ∈ Icc s y) : ε*mag x*(y-t) ≤ ε*mag x :=
    mul_le_of_le_one_right (mul_pos he hm).le (by linarith [ht.1])
  rcases lt_or_ge (tilt x) (κ*mag x) with hu|hu
  · rcases le_or_gt 0 (coeff x) with hb|hb
    · right
      intro t ht
      exact (hi t ht).trans (le_neg.mpr (((h t ht).2 ha hδ).1 hu |>.1 hb))
    left
    intro t ht
    exact (hi t ht).trans ((((h t ht).2 ha hδ).1 hu).2 hb)
  · right
    have hb := le_of_not_gt (fun hp => hn ⟨(mul_pos hκ hm).trans_le hu,hp⟩)
    have hr (t : ℝ) (ht : t ∈ Icc s y) :=
      And.intro (h t ht).1 (((h t ht).2 ha hδ).2 hu)
    intro t ht
    exact (rise (m := ε*mag x) hr ht).trans (by linarith)

lemma slow_loss {P : Data → ℝ} {L η t : ℝ}
    (h : ∀ u ∈ Icc s y, ContDiffAt ℝ 3 P (level x u) ∧ -L ≤ diff P (level x u))
    (he : P (level x y) ≤ η) (ht : t ∈ Icc s y) (hc : t ≤ y-η) :
    P (level x t) ≤ (L+1)*(y-t) := by
  linarith [rise h ht]

end CrossZero.UpperArc.Twin
