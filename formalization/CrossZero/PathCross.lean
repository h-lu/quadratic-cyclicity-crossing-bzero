module

public import CrossZero.PathOrder

@[expose] public section

/-! Two units of multiplicity with opposite endpoint signs force
exactly one simple zero. No finiteness premise is needed. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.Transition
variable {a b x y z : ℝ} {f : ℝ → ℝ} {S T : Set ℝ} {n : ℕ∞}

lemma minimum_right (hxy : x < y) (hc : ContinuousOn f (Icc x y))
    (hx : f x = 0) (hh : deriv f x = 0) (h₂ : 0 < deriv (deriv f) x) :
    ∃ v ∈ Ioo x y, 0 < f v := by
  have hg := (Chords.signs_of_deriv_pos (differentiableAt_of_deriv_ne_zero h₂.ne').hasDerivAt h₂).2
  rw [hh] at hg
  obtain ⟨t,ht,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hg
  obtain ⟨v,hv,hv'⟩ := exists_between (lt_min hxy (show x < t from ht))
  have ⟨hvy,hvt⟩ := lt_min_iff.mp hv'
  have h : StrictMonoOn f (Icc x v) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (hc.mono (Icc_subset_Icc le_rfl hvy.le))
    rw [interior_Icc]
    exact fun u hu => hs ⟨hu.1,hu.2.trans hvt⟩
  exact ⟨v,⟨hv,hvy⟩,hx ▸ h (left_mem_Icc.mpr hv.le) (right_mem_Icc.mpr hv.le) hv⟩

namespace Bound

lemma negative (h : Bound f (Ioo a b) 2) (hc : ContinuousOn f (Icc a b))
    (ha : 0 < f a) (hb : f b < 0) (hx : x ∈ Ioo a b) (he : f x = 0) :
    deriv f x < 0 := by
  have h₁ {v} (hv : v ∈ Ioo a x) (hp : f v < 0) : ∃ t ∈ Ioo a x, f t = 0 := by
    obtain ⟨t,ht,hz⟩ := intermediate_value_Ioo' hv.1.le
      (hc.mono (Icc_subset_Icc le_rfl (hv.2.trans hx.2).le)) (show (0:ℝ) ∈ _ from ⟨hp,ha⟩)
    exact ⟨t,⟨ht.1,ht.2.trans hv.2⟩,hz⟩
  have h₂ {v} (hv : v ∈ Ioo x b) (hp : 0 < f v) : ∃ t ∈ Ioo x b, f t = 0 := by
    obtain ⟨t,ht,hz⟩ := intermediate_value_Ioo' hv.2.le
      (hc.mono (Icc_subset_Icc (hx.1.trans hv.1).le le_rfl)) (show (0:ℝ) ∈ _ from ⟨hb,hp⟩)
    exact ⟨t,⟨hv.1.trans ht.1,ht.2⟩,hz⟩
  by_contra! hd
  rcases hd.eq_or_lt with hd|hd
  · obtain ⟨_,hn,hu⟩ := h.double hx he hd.symm
    rcases hn.lt_or_gt with hm|hm
    · have ht : 0 < deriv (deriv (-f)) x := by
        rw [show deriv (-f) = -(deriv f) from funext fun _ => deriv.neg,deriv.neg]
        exact neg_pos.mpr hm
      obtain ⟨v,hv,hv'⟩ := critical_minimum_left hx.1
        (hc.neg.mono (Icc_subset_Icc le_rfl hx.2.le)) (by simp [he]) (by rw [deriv.neg,← hd,neg_zero]) ht
      obtain ⟨t,ht,hz⟩ := h₁ hv (neg_pos.mp hv')
      exact ht.2.ne (hu t ⟨ht.1,ht.2.trans hx.2⟩ hz)
    obtain ⟨v,hv,hv'⟩ := minimum_right hx.2 (hc.mono (Icc_subset_Icc hx.1.le le_rfl))
      he hd.symm hm
    obtain ⟨t,ht,hz⟩ := h₂ hv hv'
    exact ht.1.ne (hu t ⟨hx.1.trans ht.1,ht.2⟩ hz).symm
  obtain ⟨hl,hr⟩ := Chords.signs_of_deriv_pos (differentiableAt_of_deriv_ne_zero hd.ne').hasDerivAt hd
  rw [he] at hl hr
  obtain ⟨l,hl,hl'⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT hx.1)).and hl).exists
  obtain ⟨r,hr,hr'⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hx.2)).and hr).exists
  obtain ⟨u,hu,hu'⟩ := h₁ hl hl'
  obtain ⟨v,hv,hv'⟩ := h₂ hr hr'
  exact (hu.2.trans hv.1).ne ((h.remove₂ hx he).unique
    (y := u) ⟨⟨hx.1.trans hv.1,hv.2⟩,hv.1.ne'⟩ hv'
    ⟨⟨hu.1,hu.2.trans hx.2⟩,hu.2.ne⟩ hu')

lemma down (h : Bound f (Ioo a b) 2) (hab : a < b) (hc : ContinuousOn f (Icc a b))
    (ha : 0 < f a) (hb : f b < 0) :
    ∃ x ∈ Ioo a b, f x = 0 ∧ deriv f x < 0 ∧ ∀ y ∈ Ioo a b, f y = 0 → y = x := by
  obtain ⟨x,hx,hz⟩ := intermediate_value_Ioo' hab.le hc (show (0:ℝ) ∈ _ from ⟨hb,ha⟩)
  have hd (t) (ht : t ∈ Icc a b) (he : f t = 0) : ∃ d < 0, HasDerivAt f d t := by
    have ht' : t ∈ Ioo a b := ⟨ht.1.lt_of_ne (by rintro rfl;exact ha.ne' he),
      ht.2.lt_of_ne (by rintro rfl;exact hb.ne he)⟩
    have hn := h.negative hc ha hb ht' he
    exact ⟨_,hn,(differentiableAt_of_deriv_ne_zero hn.ne).hasDerivAt⟩
  refine ⟨x,hx,hz,h.negative hc ha hb hx hz,?_⟩
  intro y hy hy'
  exact le_antisymm (not_lt.mp (decreasing_zeros hc hd (Ioo_subset_Icc_self hx)
    (Ioo_subset_Icc_self hy) hz hy')) (not_lt.mp (decreasing_zeros hc hd
    (Ioo_subset_Icc_self hy) (Ioo_subset_Icc_self hx) hy' hz))

lemma up (h : Bound f (Ioo a b) 2) (hab : a < b) (hc : ContinuousOn f (Icc a b))
    (ha : f a < 0) (hb : 0 < f b) :
    ∃ x ∈ Ioo a b, f x = 0 ∧ 0 < deriv f x ∧ ∀ y ∈ Ioo a b, f y = 0 → y = x := by
  simpa only [Pi.neg_apply,neg_eq_zero,deriv.neg,neg_lt_zero] using
    h.neg.down hab hc.neg (neg_pos.mpr ha) (neg_neg_of_pos hb)

end Bound
end CrossZero.Transition
