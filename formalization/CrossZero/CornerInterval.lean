module

public import CrossZero.CornerDrift

@[expose] public section

/-! Work in the decreasing coordinate all the way to a prescribed
terminal height. Keep the multiplicative unit at a stationary point. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Corner
variable {D q F T : ℝ → ℝ} {β l r t u s V W : ℝ}

def UnitSlope (D q F : ℝ → ℝ) (t : ℝ) :=
  ∃ k > 0, deriv D (q t) = k*F t ∧
    (F t = 0 → deriv (deriv D) (q t)*deriv q t = k*deriv F t)

namespace UnitSlope
variable (h : UnitSlope D q F t)
include h

lemma pos (hf : 0 < F t) : 0 < deriv D (q t) := by
  obtain ⟨_,hp,he,_⟩ := h
  exact he.trans_gt (mul_pos hp hf)

lemma neg (hf : F t < 0) : deriv D (q t) < 0 := by
  obtain ⟨_,hp,he,_⟩ := h
  exact he.trans_lt (mul_neg_of_pos_of_neg hp hf)

lemma regular_or_min (hq : deriv q t < 0) (hf : deriv F t < 0) :
    deriv D (q t) ≠ 0 ∨ 0 < deriv (deriv D) (q t) := by
  obtain ⟨_,hp,he,hd⟩ := h
  by_cases hh : F t = 0
  · exact Or.inr (pos_of_mul_neg_left ((hd hh).trans_lt (mul_neg_of_pos_of_neg hp hf)) hq.le)
  exact Or.inl (he.trans_ne (mul_ne_zero hp.ne' hh))

end UnitSlope

structure Span (D q : ℝ → ℝ) (β l t r : ℝ) : Prop where
  lo : l ≤ t
  hi : t ≤ r
  start : Peak.Prefix D β (q r)
  zero : D (q t) = 0
  turns : ∀ u ∈ Icc l r, ∃ k < 0, HasDerivAt q k u
  smooth : ∀ u ∈ Icc l r, DifferentiableAt ℝ D (q u)

namespace Span
variable (h : Span D q β l t r)
include h

lemma here : t ∈ Icc l r := ⟨h.lo,h.hi⟩
lemma slope (hu : u ∈ Icc l r) : deriv q u < 0 :=
  (h.turns u hu).choose_spec.2.deriv.trans_lt (h.turns u hu).choose_spec.1
lemma qdiff (hu : u ∈ Icc l r) : DifferentiableAt ℝ q u :=
  (h.turns u hu).choose_spec.2.differentiableAt
lemma after : Icc l t ⊆ Icc l r := Icc_subset_Icc_right h.hi
lemma before : Icc t r ⊆ Icc l r := Icc_subset_Icc_left h.lo

lemma propagate (hp : (0 ≤ β → 0 ≤ deriv D (q t) → ∀ u ∈ Icc t r, 0 ≤ deriv D (q u)) ∧
      (β ≤ 0 → deriv D (q t) ≤ 0 → ∀ u ∈ Icc t r, deriv D (q u) ≤ 0)) :
    CriticalLast D β (q l) (q t) :=
  Or.inl ((Peak.Prefix.at_end h.hi h.start (fun _ hu => h.smooth _ (h.before hu))
    (fun _ hu => h.turns _ (h.before hu)) hp).directed h.zero)

lemma positive_start (hp : 0 ≤ β) (hd : ∀ u ∈ Icc t r, 0 ≤ deriv D (q u)) : False := by
  have hm : AntitoneOn (D ∘ q) (Icc t r) := by
    have hs (x) (hx : x ∈ Icc t r) := (h.smooth _ (h.before hx)).hasDerivAt.comp x
      (h.qdiff (h.before hx)).hasDerivAt
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun x hx => (hs x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hs x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    intro x hx
    have hy := interior_subset hx
    rw [(hs _ hy).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (hd _ hy) (h.slope (h.before hy)).le
  have hh := right_mem_Icc.mpr h.hi
  exact ((h.start.1 hp (hd _ hh)).trans_le
    (hm (left_mem_Icc.mpr h.hi) hh h.hi)).ne h.zero.symm

lemma last (hp : ∀ u ∈ Ico l t, 0 < deriv D (q u)) :
    ∀ y ∈ Ioc (q t) (q l), D y ≠ 0 := by
  have hc : ContinuousOn q (Icc l t) :=
    fun u hu => (h.qdiff (h.after hu)).continuousAt.continuousWithinAt
  have hm : StrictAntiOn (D ∘ q) (Icc l t) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun u hu => ((h.smooth _ (h.after hu)).comp u (h.qdiff (h.after hu))).continuousAt.continuousWithinAt)
    rw [interior_Icc]
    intro u hu
    have hi := h.after (Ioo_subset_Icc_self hu)
    rw [((h.smooth u hi).hasDerivAt.comp u (h.qdiff hi).hasDerivAt).deriv]
    exact mul_neg_of_pos_of_neg (hp _ (Ioo_subset_Ico_self hu)) (h.slope hi)
  intro y hy
  obtain ⟨s,hs,rfl⟩ := intermediate_value_Icc' h.lo hc (Ioc_subset_Icc_self hy)
  have hst := hs.2.lt_of_ne fun he => hy.1.ne (congrArg q he.symm)
  exact (h.zero.symm.trans_lt (hm hs (right_mem_Icc.mpr h.lo) hst)).ne'

end Span
end CrossZero.UpperArc.Corner
