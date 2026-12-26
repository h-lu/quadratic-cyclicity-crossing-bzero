module

public import CrossZero.CuspInverse

@[expose] public section

/-! A cubic crossing is obtained from the minimum of the logarithmic
slope ratio. A nearby opposite crossing creates one more root on each side. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Cusp

variable {p : Params} {Q a b : ℝ}

lemma left_pos {g : ℝ → ℝ} (hz : g Q = 0) (hc : ContinuousAt g Q)
    (hd : ∀ᶠ t in 𝓝[<] Q, deriv g t < 0) : ∀ᶠ t in 𝓝[<] Q, 0 < g t := by
  obtain ⟨u,hu,hs⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hd
  filter_upwards [Ioo_mem_nhdsLT hu] with t ht
  have hh : StrictAntiOn g (Icc t Q) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    · intro x hx
      rcases hx.2.eq_or_lt with rfl|h
      · exact hc.continuousWithinAt
      exact (differentiableAt_of_deriv_ne_zero
        (show deriv g x < 0 from hs ⟨ht.1.trans_le hx.1,h⟩).ne).continuousAt.continuousWithinAt
    rw [interior_Icc]
    exact fun _ hx => hs ⟨ht.1.trans hx.1,hx.2⟩
  exact hz ▸ hh (left_mem_Icc.mpr ht.2.le) (right_mem_Icc.mpr ht.2.le) ht.2

lemma right_pos {g : ℝ → ℝ} (hz : g Q = 0) (hc : ContinuousAt g Q)
    (hd : ∀ᶠ t in 𝓝[>] Q, 0 < deriv g t) : ∀ᶠ t in 𝓝[>] Q, 0 < g t := by
  obtain ⟨u,hu,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hd
  filter_upwards [Ioo_mem_nhdsGT hu] with t ht
  have hh : StrictMonoOn g (Icc Q t) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · intro x hx
      rcases hx.1.eq_or_lt with rfl|h
      · exact hc.continuousWithinAt
      exact (differentiableAt_of_deriv_ne_zero
        (show 0 < deriv g x from hs ⟨h,hx.2.trans_lt ht.2⟩).ne').continuousAt.continuousWithinAt
    rw [interior_Icc]
    exact fun _ hx => hs ⟨hx.1,hx.2.trans ht.2⟩
  exact hz ▸ hh (left_mem_Icc.mpr ht.1.le) (right_mem_Icc.mpr ht.1.le) ht.1

theorem Triple.signs (h : Triple p Q) (hn : 0 < deriv (deriv (p.D 1)) Q) :
    (∀ᶠ t in 𝓝[<] Q, 0 < p.f t) ∧ (∀ᶠ t in 𝓝[>] Q, p.f t < 0) := by
  have hd := Chords.signs_of_deriv_pos (differentiableAt_of_deriv_ne_zero hn.ne').hasDerivAt hn
  rw [h.2.2.2] at hd
  have hc := (h.1.D_smooth 1).here.continuousAt
  constructor
  · apply left_pos h.2.1 h.1.f_smooth.continuousAt
    filter_upwards [h.1.eventually.filter_mono nhdsWithin_le_nhds,
      left_pos h.2.2.1 hc hd.1] with t ht hp
    exact (Realization.falling_iff ht).mpr hp
  have he : ∀ᶠ t in 𝓝[>] Q, 0 < (-p.f) t := by
    apply right_pos (by simp [h.2.1]) h.1.f_smooth.continuousAt.neg
    filter_upwards [h.1.eventually.filter_mono nhdsWithin_le_nhds,
      right_pos h.2.2.1 hc hd.2] with t ht hp
    rw [deriv.neg,neg_pos]
    exact (Realization.falling_iff ht).mpr hp
  simpa using he

lemma two_more (ha : a < Q) (hb : Q < b) (ho : ∀ t ∈ Icc a b, p.openTurn t)
    (hl : 0 < p.f a) (hr : p.f b < 0) (he : p.f Q = 0) (hd : p.D 1 Q < 0) :
    (∃ t ∈ Ioo a Q, p.f t = 0) ∧ ∃ t ∈ Ioo Q b, p.f t = 0 := by
  have hq := ho Q ⟨ha.le,hb.le⟩
  have hder := hq.f_deriv one_ne_zero
  have h := Chords.signs_of_deriv_pos hder (mul_pos_of_neg_of_neg hq.slopes.2
    (by rw [div_one,sub_neg,Real.exp_lt_one_iff]; exact hd))
  rw [he] at h
  have hc : ContinuousOn p.f (Icc a b) :=
    fun t ht => (ho _ ht).f_smooth.continuousAt.continuousWithinAt
  obtain ⟨s,hs,hs'⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT ha)).and h.1).exists
  obtain ⟨t,ht,ht'⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hb)).and h.2).exists
  obtain ⟨v,hv,hv',_⟩ := ImplicitRoots.first_root hs.1
    (hc.mono (Icc_subset_Icc le_rfl (hs.2.trans hb).le)) (mul_neg_of_pos_of_neg hl hs')
  obtain ⟨w,hw,hw',_⟩ := ImplicitRoots.first_root ht.2
    (hc.mono (Icc_subset_Icc (ha.trans ht.1).le le_rfl)) (mul_neg_of_pos_of_neg ht' hr)
  exact ⟨⟨v,⟨hv.1,hv.2.trans hs.2⟩,hv'⟩,w,⟨ht.1.trans hw.1,hw.2⟩,hw'⟩

end CrossZero.Cusp
