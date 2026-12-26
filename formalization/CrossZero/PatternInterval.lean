module

public import CrossZero.PeakPattern
public import CrossZero.CriticalLast

@[expose] public section

/-! The two signs at a cut and the exact comparison pattern on
the remaining interval. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.UpperArc.Peak
variable {D H T : ℝ → ℝ} {L R a b x y β : ℝ}


def Prefix (D : ℝ → ℝ) (β a : ℝ) :=
  (0 ≤ β → 0 ≤ deriv D a → 0 < D a) ∧ (β ≤ 0 → deriv D a ≤ 0 → D a < 0)

structure OnSpan (D H T : ℝ → ℝ) (L R β a b : ℝ) : Prop where
  atTurn : ∀ t ∈ Icc a b, Pattern D H T L R t
  smooth : ∀ t ∈ Icc a b, DifferentiableAt ℝ D t
  polar : Polar β L R
  start : Prefix D β a

namespace Pattern
variable (h : Pattern D H T L R x)
include h

lemma diff : DifferentiableAt ℝ H x := h.slope.choose_spec.2.differentiableAt

lemma up (hx : 0 < H x) : 0 < deriv D x := by
  obtain ⟨_,he,h₀,_⟩ := h.unit
  rw [h₀];exact mul_pos he hx

lemma down (hx : H x < 0) : deriv D x < 0 := by
  obtain ⟨_,he,h₀,_⟩ := h.unit
  rw [h₀];exact mul_neg_of_pos_of_neg he hx

lemma nonneg (hx : 0 ≤ H x) : 0 ≤ deriv D x := by
  obtain ⟨_,he,h₀,_⟩ := h.unit
  rw [h₀];exact mul_nonneg he.le hx

lemma nonpos (hx : H x ≤ 0) : deriv D x ≤ 0 := by
  obtain ⟨_,he,h₀,_⟩ := h.unit
  rw [h₀];exact mul_nonpos_of_nonneg_of_nonpos he.le hx

lemma simple_or_min (h₁ : 0 < deriv H x) :
    deriv D x ≠ 0 ∨ 0 < deriv (deriv D) x := by
  obtain ⟨_,he,h₀,h₂⟩ := h.unit
  by_cases hh : H x = 0
  · exact Or.inr ((h₂ hh).trans_gt (mul_pos he h₁))
  exact Or.inl (h₀.trans_ne (mul_ne_zero he.ne' hh))

end Pattern

namespace OnSpan
variable (s : OnSpan D H T L R β a b)
include s

lemma test : StrictAntiOn T (Icc a b) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun t ht => (differentiableAt_of_deriv_ne_zero
      (s.atTurn t ht).fall.ne).continuousAt.continuousWithinAt)
  exact fun t ht => (s.atTurn t (interior_subset ht)).fall

lemma positive_side (hx : x ∈ Icc a b) (hs : 0 ≤ β)
    (hp : ∀ t ∈ Icc a x, 0 ≤ H t) : 0 < D x := by
  have hi := Icc_subset_Icc (le_refl a) hx.2
  have hm : MonotoneOn D (Icc a x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t ht => (s.smooth t (hi ht)).continuousAt.continuousWithinAt)
      (fun t ht => (s.smooth t (hi (interior_subset ht))).differentiableWithinAt)
    exact fun t ht => (s.atTurn t (hi (interior_subset ht))).nonneg (hp t (interior_subset ht))
  have ha := left_mem_Icc.mpr hx.1
  exact (s.start.1 hs ((s.atTurn _ (hi ha)).nonneg (hp _ ha))).trans_le
    (hm ha (right_mem_Icc.mpr hx.1) hx.1)

lemma negative_side (hx : x ∈ Icc a b) (hs : β ≤ 0)
    (hp : ∀ t ∈ Icc a x, H t ≤ 0) : D x < 0 := by
  have hi := Icc_subset_Icc (le_refl a) hx.2
  have hm : AntitoneOn D (Icc a x) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun t ht => (s.smooth t (hi ht)).continuousAt.continuousWithinAt)
      (fun t ht => (s.smooth t (hi (interior_subset ht))).differentiableWithinAt)
    exact fun t ht => (s.atTurn t (hi (interior_subset ht))).nonpos (hp t (interior_subset ht))
  have ha := left_mem_Icc.mpr hx.1
  exact (hm ha (right_mem_Icc.mpr hx.1) hx.1).trans_lt
    (s.start.2 hs ((s.atTurn _ (hi ha)).nonpos (hp _ ha)))

lemma last_up (hx : x ∈ Icc a b) (hz : D x = 0)
    (hp : ∀ t ∈ Ioc x b, 0 < H t) : ∀ y ∈ Ioc x b, D y ≠ 0 := by
  have hi := Icc_subset_Icc hx.1 (le_refl b)
  have hm : StrictMonoOn D (Icc x b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t ht => (s.smooth t (hi ht)).continuousAt.continuousWithinAt)
    rw [interior_Icc]
    exact fun t ht => (s.atTurn t (hi (Ioo_subset_Icc_self ht))).up (hp t (Ioo_subset_Ioc_self ht))
  intro y hy
  exact (hz.symm.trans_lt (hm (left_mem_Icc.mpr hx.2) (Ioc_subset_Icc_self hy) hy.1)).ne'

end OnSpan
end CrossZero.UpperArc.Peak
