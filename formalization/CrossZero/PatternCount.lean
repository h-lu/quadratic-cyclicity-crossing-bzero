module

public import CrossZero.PatternInterval

@[expose] public section

/-! The first increase contains no zero if it starts at the
positive cut. Thus a stationary contact can only be a minimum. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.UpperArc.Peak
variable {D H T : ℝ → ℝ} {L R a b x y β : ℝ}


namespace OnSpan
variable (s : OnSpan D H T L R β a b)
include s

lemma first_nonneg (hx : x ∈ Icc a b) (hz : D x = 0)
    (hl : 0 < L) (hr : 0 < R) (h : 0 ≤ H x) : T x < R := by
  by_contra! ht
  have hi := Icc_subset_Icc (le_refl a) hx.2
  have hm : AntitoneOn H (Icc a x) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun t hh => (s.atTurn t (hi hh)).diff.continuousAt.continuousWithinAt)
      (fun t hh => (s.atTurn t (hi (interior_subset hh))).diff.differentiableWithinAt)
    intro t hh
    have hy := interior_subset hh
    obtain ⟨k,hk,hk'⟩ := (s.atTurn _ (hi hy)).slope
    rw [hk'.deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_pos hk hl).le
      (sub_nonpos.mpr (ht.trans (s.test.antitoneOn (hi hy) hx hy.2)))
  have hp := s.positive_side hx (s.polar.1 hl.le hr.le).le
    (fun _ hh => h.trans (hm hh (right_mem_Icc.mpr hx.1) hh.2))
  exact hp.ne' hz

lemma both_positive (hx : x ∈ Icc a b) (hz : D x = 0) (hl : 0 < L) (hr : 0 < R) :
    CriticalLast D β b x := by
  have hβ := s.polar.1 hl.le hr.le
  rcases lt_or_ge (H x) 0 with hh|hh
  · exact Or.inl (mul_neg_of_pos_of_neg hβ ((s.atTurn _ hx).down hh))
  have ht := s.first_nonneg hx hz hl hr hh
  have hi := Icc_subset_Icc hx.1 (le_refl b)
  have hd (t) (hm : t ∈ Icc x b) : 0 < deriv H t := by
    obtain ⟨k,hk,hk'⟩ := (s.atTurn _ (hi hm)).slope
    rw [hk'.deriv]
    exact mul_pos (mul_pos hk hl) (sub_pos.mpr
      (lt_of_le_of_lt (s.test.antitoneOn hx (hi hm) hm.1) ht))
  have hm : StrictMonoOn H (Icc x b) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t ht => (s.atTurn _ (hi ht)).diff.continuousAt.continuousWithinAt)
      fun t ht => hd t (interior_subset ht)
  have ha := left_mem_Icc.mpr hx.2
  exact Or.inr ⟨((s.atTurn _ hx).simple_or_min (hd _ ha)).imp_right (fun h => ⟨hβ.le,h⟩),
    s.last_up hx hz fun _ hy => hh.trans_lt (hm ha (Ioc_subset_Icc_self hy) hy.1)⟩

lemma directed_negative (hx : x ∈ Icc a b) (hz : D x = 0) (hl : L < 0) (hr : R < 0) :
    β*deriv D x < 0 := by
  have hβ := s.polar.2 hl.le hr.le
  have hm : StrictMonoOn H (Icc a b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t ht => (s.atTurn _ ht).diff.continuousAt.continuousWithinAt)
    intro t ht
    obtain ⟨k,hk,hk'⟩ := (s.atTurn _ (interior_subset ht)).slope
    rw [hk'.deriv]
    exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hk hl)
      (sub_neg.mpr (hr.trans (s.atTurn _ (interior_subset ht)).pos))
  have hh : 0 < H x := by
    by_contra! hh
    exact (s.negative_side hx hβ.le (fun _ ht =>
      (hm.monotoneOn ⟨ht.1,ht.2.trans hx.2⟩ hx ht.2).trans hh)).ne hz
  exact mul_neg_of_neg_of_pos hβ ((s.atTurn _ hx).up hh)

theorem directed_nonpos (hx : x ∈ Icc a b) (hz : D x = 0) (hβ : β ≤ 0) :
    β*deriv D x < 0 := by
  have hn := at_zero_ne s.polar
  by_cases hl : L < 0
  · rcases lt_or_ge R 0 with hr|hr
    · exact s.directed_negative hx hz hl hr
    exact False.elim ((s.negative_side hx hβ fun _ ht =>
      ((s.atTurn _ ⟨ht.1,ht.2.trans hx.2⟩).neg hl.le hr hn).le).ne hz)
  have hr : R < 0 := not_le.mp fun hr => (s.polar.1 (not_lt.mp hl) hr).not_ge hβ
  have hh (t) (ht : t ∈ Icc a b) := (s.atTurn _ ht).plus (not_lt.mp hl) hr.le hn
  have hb : β < 0 := by
    by_contra! hb
    exact (s.positive_side hx hb fun _ ht => (hh _ ⟨ht.1,ht.2.trans hx.2⟩).le).ne' hz
  exact mul_neg_of_neg_of_pos hb ((s.atTurn _ hx).up (hh _ hx))

lemma both_negative (hx : x ∈ Icc a b) (hz : D x = 0) (hl : L < 0) (hr : R < 0) :
    CriticalLast D β b x := by
  exact Or.inl (s.directed_negative hx hz hl hr)

theorem classify (hx : x ∈ Icc a b) (hz : D x = 0) :
    CriticalLast D β b x := by
  have hn := at_zero_ne s.polar
  by_cases h₁ : L ≤ 0 ∧ 0 ≤ R
  · have hh (t) (ht : t ∈ Icc a b) := (s.atTurn _ ht).neg h₁.1 h₁.2 hn
    have hp : 0 < β := by
      by_contra! h
      exact (s.negative_side hx h (fun _ hy => (hh _ ⟨hy.1,hy.2.trans hx.2⟩).le)).ne hz
    exact Or.inl (mul_neg_of_pos_of_neg hp ((s.atTurn _ hx).down (hh _ hx)))
  by_cases h₂ : 0 ≤ L ∧ R ≤ 0
  · have hh (t) (ht : t ∈ Icc a b) := (s.atTurn _ ht).plus h₂.1 h₂.2 hn
    exact Or.inr ⟨Or.inl ((s.atTurn _ hx).up (hh _ hx)).ne',
      s.last_up hx hz fun _ hy => hh _ ⟨hx.1.trans hy.1.le,hy.2⟩⟩
  rcases le_or_gt L 0 with hl|hl
  · have hr := not_le.mp (fun h => h₁ ⟨hl,h⟩)
    exact s.both_negative hx hz (not_le.mp (fun h => h₂ ⟨h,hr.le⟩)) hr
  exact s.both_positive hx hz hl (not_le.mp fun hr => h₂ ⟨hl.le,hr⟩)

theorem count (u : Finset ℝ) (hu : ∀ t ∈ u, t ∈ Icc a b ∧ D t = 0) :
    ∑ t ∈ u, zeroOrder D t ≤ 2 :=
  critical_last_count (fun t ht => (s.smooth t ht).continuousAt.continuousWithinAt)
    (fun _ => s.classify) u hu

end OnSpan
end CrossZero.UpperArc.Peak
