module

public import CrossZero.SimpleCrossing
public import CrossZero.ClosingCount

@[expose] public section

/-! A common strictly negative crossing direction gives a weighted
bound, including for zeros at either endpoint. -/
noncomputable section
open Set Filter Topology
namespace CrossZero

variable {f : ℝ → ℝ} {a b x y β : ℝ}

lemma decreasing_zeros (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Icc a b, f t = 0 → ∃ d < 0, HasDerivAt f d t)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (h1 : f x = 0) (h2 : f y = 0) : ¬ x < y := by
  intro hxy
  obtain ⟨_,hn,hdx⟩ := hd _ hx h1
  obtain ⟨u,hu,hu'⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hxy)).and
    (Chords.signs_of_deriv_neg hdx hn).2).exists
  rw [h1] at hu'
  obtain ⟨_,hm,hdy⟩ := hd _ hy h2
  obtain ⟨v,hv,hv'⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT hu.2)).and
    (Chords.signs_of_deriv_neg hdy hm).1).exists
  rw [h2] at hv'
  have hs : Icc u v ⊆ Icc a b := Icc_subset_Icc (hx.1.trans hu.1.le) (hv.2.le.trans hy.2)
  obtain ⟨z,hz,hz',hf⟩ := ImplicitRoots.first_root hv.1 (hc.mono hs)
    (mul_neg_of_neg_of_pos hu' hv')
  obtain ⟨_,hn',hdz⟩ := hd _ (hs (Ioo_subset_Icc_self hz)) hz'
  obtain ⟨w,hw,hw'⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT hz.1)).and
    (Chords.signs_of_deriv_neg hdz hn').1).exists
  rw [hz'] at hw'
  obtain ⟨t,ht,he,_⟩ := ImplicitRoots.first_root hw.1
    (hc.mono ((Icc_subset_Icc le_rfl (hw.2.trans hz.2).le).trans hs))
    (mul_neg_of_neg_of_pos hu' hw')
  exact hf _ ⟨ht.1,ht.2.trans hw.2⟩ he

theorem oriented_count (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Icc a b, f t = 0 → β * deriv f t < 0)
    (s : Finset ℝ) (hs : ∀ t ∈ s, t ∈ Icc a b ∧ f t = 0) :
    ∑ t ∈ s, zeroOrder f t ≤ 1 := by
  rcases s.eq_empty_or_nonempty with h|⟨z,hz⟩
  · simp [h]
  have hn (t) (ht : t ∈ Icc a b) (he : f t = 0) : deriv f t ≠ 0 :=
    right_ne_zero_of_mul (hd _ ht he).ne
  have hb := left_ne_zero_of_mul (hd _ (hs z hz).1 (hs z hz).2).ne
  let g (t : ℝ) := β * f t
  have hg : ContinuousOn g (Icc a b) := continuousOn_const.mul hc
  have hdg (t) (ht : t ∈ Icc a b) (he : g t = 0) : ∃ d < 0, HasDerivAt g d t := by
    have ht' := (mul_eq_zero.mp he).resolve_left hb
    exact ⟨_,hd _ ht ht',(differentiableAt_of_deriv_ne_zero (hn _ ht ht')).hasDerivAt.const_mul β⟩
  have hz' (t) (ht : t ∈ s) : g t = 0 := by unfold g; rw [(hs t ht).2,mul_zero]
  have h1 (t) (ht : t ∈ s) : zeroOrder f t ≤ 1 := by
    have hh := zeroOrder_le (f := f) (x := t) (m := 1) (by
      simpa using hn _ (hs t ht).1 (hs t ht).2)
    simpa using hh
  have hsub : s = {z} := by
    ext t
    rw [Finset.mem_singleton]
    refine ⟨fun ht => ?_,by rintro rfl; exact hz⟩
    exact le_antisymm
      (not_lt.mp (decreasing_zeros hg hdg (hs z hz).1 (hs t ht).1 (hz' _ hz) (hz' _ ht)))
      (not_lt.mp (decreasing_zeros hg hdg (hs t ht).1 (hs z hz).1 (hz' _ ht) (hz' _ hz)))
  rw [hsub,Finset.sum_singleton]
  exact h1 z hz

end CrossZero
