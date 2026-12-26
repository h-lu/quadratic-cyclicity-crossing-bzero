module

public import CrossZero.OrientedZeros

@[expose] public section

/-! A final exceptional critical zero, including a double minimum
at the right endpoint. No prior finiteness of the zero set is assumed. -/
noncomputable section
open Set Filter Topology
namespace CrossZero
variable {D : ℝ → ℝ} {β a b x y : ℝ}

def CriticalLast (D : ℝ → ℝ) (β b x : ℝ) :=
  β * deriv D x < 0 ∨
    ((deriv D x ≠ 0 ∨ 0 ≤ β ∧ 0 < deriv (deriv D) x) ∧
      ∀ y ∈ Ioc x b, D y ≠ 0)

lemma CriticalLast.before (h : CriticalLast D β b x) (hy : y ∈ Ioc x b) (hz : D y = 0) :
    β * deriv D x < 0 := h.resolve_right fun he => he.2 y hy hz

lemma CriticalLast.multiple (h : CriticalLast D β b x) (hh : deriv D x = 0) :
    0 ≤ β ∧ 0 < deriv (deriv D) x := by
  exact (h.resolve_left (by rw [hh,mul_zero];simp)).1.resolve_left (fun hn => hn hh)

lemma order_one_bound (h : deriv D x ≠ 0) : zeroOrder D x ≤ 1 := by
  simpa using (zeroOrder_le (f := D) (x := x) (m := 1) (by simpa using h))

lemma critical_minimum_left (hxy : x < y) (hc : ContinuousOn D (Icc x y))
    (hy : D y = 0) (hh : deriv D y = 0) (h₂ : 0 < deriv (deriv D) y) :
    ∃ v ∈ Ioo x y, 0 < D v := by
  have hg := (Chords.signs_of_deriv_pos (differentiableAt_of_deriv_ne_zero h₂.ne').hasDerivAt h₂).1
  rw [hh] at hg
  obtain ⟨t,ht,hs⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hg
  obtain ⟨v,hv,hv'⟩ := exists_between (max_lt hxy ht)
  have hvx := (le_max_left _ _).trans_lt hv
  have hvt := (le_max_right _ _).trans_lt hv
  have h : StrictAntiOn D (Icc v y) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (hc.mono (Icc_subset_Icc hvx.le le_rfl))
    rw [interior_Icc]
    exact fun u hu => hs ⟨hvt.trans hu.1,hu.2⟩
  exact ⟨v,⟨hvx,hv'⟩,hy ▸ h (left_mem_Icc.mpr hv'.le) (right_mem_Icc.mpr hv'.le) hv'⟩

lemma no_earlier (hxy : x < y) (hc : ContinuousOn D (Icc x y))
    (hx : D x = 0) (hy : D y = 0) (hh : deriv D y = 0) (h₂ : 0 < deriv (deriv D) y)
    (hd : ∀ t ∈ Ico x y, D t = 0 → deriv D t < 0) : False := by
  obtain ⟨v,hv,hv'⟩ := critical_minimum_left hxy hc hy hh h₂
  have h₀ := hd x ⟨le_rfl,hxy⟩ hx
  have hu := (Chords.signs_of_deriv_neg (differentiableAt_of_deriv_ne_zero h₀.ne).hasDerivAt h₀).2
  rw [hx] at hu
  obtain ⟨u,hu₁,hu₂⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hv.1)).and hu).exists
  obtain ⟨t,ht,hz,_⟩ := ImplicitRoots.first_root hu₁.2
    (hc.mono (Icc_subset_Icc hu₁.1.le hv.2.le)) (mul_neg_of_neg_of_pos hu₂ hv')
  have hxt := hu₁.1.trans ht.1
  refine decreasing_zeros (hc.mono (Icc_subset_Icc le_rfl hv.2.le)) ?_
    (left_mem_Icc.mpr hv.1.le) (show t ∈ Icc x v from ⟨hxt.le,ht.2.le⟩) hx hz hxt
  intro z h he
  have hh' := hd z ⟨h.1,h.2.trans_lt hv.2⟩ he
  exact ⟨_,hh',(differentiableAt_of_deriv_ne_zero hh'.ne).hasDerivAt⟩

theorem critical_last_count (hc : ContinuousOn D (Icc a b))
    (hd : ∀ x ∈ Icc a b, D x = 0 → CriticalLast D β b x)
    (s : Finset ℝ) (hs : ∀ x ∈ s, x ∈ Icc a b ∧ D x = 0) :
    ∑ x ∈ s, zeroOrder D x ≤ 2 := by
  classical
  rcases s.eq_empty_or_nonempty with he|hn
  · simp [he]
  let y := s.max' hn
  have hy : y ∈ s := s.max'_mem hn
  obtain ⟨hym,hz⟩ := hs y hy
  have he (t) (ht : t ∈ Ico a y) (h : D t = 0) : β*deriv D t < 0 :=
    (hd t ⟨ht.1,ht.2.le.trans hym.2⟩ h).before ⟨ht.2,hym.2⟩ hz
  have hu (x) (hx : x ∈ s.erase y) : x ∈ Ico a y ∧ D x = 0 := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_erase.mp hx
    exact ⟨⟨(hs _ h₂).1.1,lt_of_le_of_ne (s.le_max' _ h₂) h₁⟩,(hs _ h₂).2⟩
  rw [← Finset.sum_erase_add _ _ hy]
  by_cases hh : deriv D y = 0
  · obtain ⟨hb,h₂⟩ := (hd _ hym hz).multiple hh
    have hnil : s.erase y = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hx',ht⟩ := hu x hx
      exact no_earlier hx'.2 (hc.mono (Icc_subset_Icc hx'.1 hym.2)) ht hz hh h₂
        fun t hi h => neg_of_mul_neg_right (he t ⟨hx'.1.trans hi.1,hi.2⟩ h) hb
    rw [hnil,Finset.sum_empty,zero_add,zeroOrder_deriv hz]
    exact (add_le_add_left (order_one_bound h₂.ne') _).trans (by norm_num)
  have hh' : ∑ x ∈ s.erase y, zeroOrder D x ≤ 1 := by
    rcases (s.erase y).eq_empty_or_nonempty with h|h
    · simp [h]
    let z := (s.erase y).max' h
    have ht := (hu z ((s.erase y).max'_mem h)).1.2
    exact oriented_count (hc.mono (Icc_subset_Icc le_rfl (ht.le.trans hym.2)))
      (fun t hi => he t ⟨hi.1,hi.2.trans_lt ht⟩) _
      fun x hx => ⟨⟨(hu _ hx).1.1,(s.erase y).le_max' _ hx⟩,(hu _ hx).2⟩
  exact (add_le_add hh' (order_one_bound hh)).trans (by norm_num)

end CrossZero
