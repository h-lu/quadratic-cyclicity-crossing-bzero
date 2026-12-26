module

public import CrossZero.CornerInterval

@[expose] public section

/-! A single increasing comparison controls the possible reversal.
The zero at the reversal itself can only be a double minimum. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Corner
variable {D q F T : ℝ → ℝ} {β l r t u s V W : ℝ}

namespace Span
variable (h : Span D q β l t r)
include h

lemma directed_neg (hp : ∀ u ∈ Icc l r, deriv D (q u) < 0) :
    CriticalLast D β (q l) (q t) :=
  h.propagate ⟨fun _ hh => ((hp t h.here).not_ge hh).elim,fun _ _ _ hu => (hp _ (h.before hu)).le⟩

lemma directed_pos (hp : ∀ u ∈ Icc l r, 0 < deriv D (q u)) :
    CriticalLast D β (q l) (q t) :=
  h.propagate ⟨fun _ _ _ hu => (hp _ (h.before hu)).le,fun _ hh => ((hp t h.here).not_ge hh).elim⟩

lemma down (hb : β < 0) (hu : ∀ x ∈ Icc l r, UnitSlope D q F x)
    (hd : ∀ x ∈ Icc l r, deriv F x < 0) :
    CriticalLast D β (q l) (q t) := by
  have hm : StrictAntiOn F (Icc l r) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun _ hx => (differentiableAt_of_deriv_ne_zero (hd _ hx).ne).continuousAt.continuousWithinAt)
      (fun _ hx => hd _ (interior_subset hx))
  apply h.propagate
  refine ⟨fun hβ => (hb.not_ge hβ).elim,fun _ ht x hx => ?_⟩
  have hf : F t ≤ 0 := le_of_not_gt fun hp => ((hu _ h.here).pos hp).not_ge ht
  obtain ⟨k,hk,he,_⟩ := hu x (h.before hx)
  rw [he]
  exact mul_nonpos_of_nonneg_of_nonpos hk.le
    ((hm.antitoneOn h.here (h.before hx) hx.1).trans hf)

lemma ascending (hb : 0 ≤ β) (hu : ∀ x ∈ Icc l r, UnitSlope D q F x)
    (he : 0 ≤ F t) (hd : ∀ x ∈ Icc l t, deriv F x < 0) :
    CriticalLast D β (q l) (q t) := by
  have hm : StrictAntiOn F (Icc l t) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun _ hx => (differentiableAt_of_deriv_ne_zero (hd _ hx).ne).continuousAt.continuousWithinAt)
      (fun _ hx => hd _ (interior_subset hx))
  have ht := right_mem_Icc.mpr h.lo
  refine Or.inr ⟨((hu _ h.here).regular_or_min (h.slope h.here) (hd t ht)).imp_right
    (fun hv => ⟨hb,hv⟩),h.last ?_⟩
  intro x hx
  have hi := Ico_subset_Icc_self hx
  exact (hu _ (h.after hi)).pos (he.trans_lt (hm hi ht hx.2))

lemma rising (hb : 0 < β) (hu : ∀ x ∈ Icc l r, UnitSlope D q F x)
    (hd : ∀ x ∈ Icc l r, deriv F x < 0) :
    CriticalLast D β (q l) (q t) := by
  rcases lt_or_ge (F t) 0 with hn|hp
  · exact Or.inl (mul_neg_of_pos_of_neg hb ((hu t h.here).neg hn))
  exact h.ascending hb.le hu hp fun _ hx => hd _ (h.after hx)

lemma reversal (hb : 0 < β) (hu : ∀ x ∈ Icc l r, UnitSlope D q F x)
    (hd : ∀ x ∈ Icc l r, 0 < deriv T x ∧ ∃ k > 0, HasDerivAt F (k*T x) x) :
    CriticalLast D β (q l) (q t) := by
  rcases lt_or_ge (F t) 0 with hn|hp
  · exact Or.inl (mul_neg_of_pos_of_neg hb ((hu t h.here).neg hn))
  have hm : StrictMonoOn T (Icc l r) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun _ hx => (differentiableAt_of_deriv_ne_zero (hd _ hx).1.ne').continuousAt.continuousWithinAt)
      (fun _ hx => (hd _ (interior_subset hx)).1)
  have ht : T t < 0 := by
    by_contra! ht
    have hh (x) (hx : x ∈ Icc t r) := (hd _ (h.before hx)).2.choose_spec.2.differentiableAt
    have hv : MonotoneOn F (Icc t r) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun x hx => (hh x hx).continuousAt.continuousWithinAt)
        (fun x hx => (hh x (interior_subset hx)).differentiableWithinAt)
      intro x hx
      have hi := h.before (interior_subset hx)
      obtain ⟨k,hk,hk'⟩ := (hd x hi).2
      rw [hk'.deriv]
      exact mul_nonneg hk.le (ht.trans (hm.monotoneOn h.here hi (interior_subset hx).1))
    apply h.positive_start hb.le
    intro x hx
    obtain ⟨k,hk,hk',_⟩ := hu x (h.before hx)
    rw [hk']
    exact mul_nonneg hk.le (hp.trans (hv (left_mem_Icc.mpr h.hi) hx hx.1))
  apply h.ascending hb.le hu hp
  intro x hx
  obtain ⟨k,hk,hk'⟩ := (hd _ (h.after hx)).2
  rw [hk'.deriv]
  exact mul_neg_of_pos_of_neg hk ((hm.monotoneOn (h.after hx) h.here hx.2).trans_lt ht)

end Span
end CrossZero.UpperArc.Corner
