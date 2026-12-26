module

public import CrossZero.Oscillation

@[expose] public section

/-! The two level crossings adjacent to an excursion below a given
height. No assumptions on other critical points enter these lemmas. -/

noncomputable section
open Set Filter Topology
namespace CrossZero

variable {f g : ℝ → ℝ} {a b c : ℝ}

lemma last_down (hab : a < b) (ha : c < f a) (hb : f b < c)
    (hd : ∀ t ∈ Icc a b, HasDerivAt f (g t) t) :
    ∃ t ∈ Ioo a b, f t = c ∧ g t ≤ 0 ∧ ∀ u ∈ Ioc t b, f u < c := by
  have hc : ContinuousOn f (Icc a b) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  let K := Icc a b ∩ f ⁻¹' Ici c
  have hk : IsCompact K := isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  obtain ⟨t,⟨ht,hle⟩,hm⟩ := hk.exists_isGreatest ⟨a,left_mem_Icc.mpr hab.le,ha.le⟩
  change c ≤ f t at hle
  have htb : t < b := ht.2.lt_of_ne fun e => hb.not_ge (e ▸ hle)
  have hlt (u) (hu : u ∈ Ioc t b) : f u < c :=
    lt_of_not_ge fun h => hu.1.not_ge (hm ⟨⟨ht.1.trans hu.1.le,hu.2⟩,h⟩)
  have he : f t = c := by
    apply le_antisymm _ hle
    by_contra! h
    obtain ⟨u,hu,hf⟩ := ((eventually_mem_set.mpr (Ioc_mem_nhdsGT htb)).and
      (((hd t ht).continuousAt.eventually (lt_mem_nhds h)).filter_mono nhdsWithin_le_nhds)).exists
    exact (hlt u hu).not_ge (le_of_lt hf)
  refine ⟨t,⟨ht.1.lt_of_ne (fun e => ha.ne' (e.symm ▸ he)),htb⟩,he,?_,hlt⟩
  by_contra! h
  obtain ⟨u,hu,hf⟩ := ((eventually_mem_set.mpr (Ioc_mem_nhdsGT htb)).and
    (Chords.signs_of_deriv_pos (hd t ht) h).2).exists
  exact (hlt u hu).not_ge (he.symm.trans_le hf.le)

lemma first_up (hab : a < b) (ha : f a < c) (hb : c < f b)
    (hd : ∀ t ∈ Icc a b, HasDerivAt f (g t) t) :
    ∃ t ∈ Ioo a b, f t = c ∧ 0 ≤ g t ∧ ∀ u ∈ Ico a t, f u < c := by
  have hd' (s) (hs : s ∈ Icc (-b) (-a)) :
      HasDerivAt (fun t => f (0-t)) (-(g (0-s))) s :=
    HasDerivAt.comp_const_sub 0 s (hd _ ⟨by linarith [hs.2],by linarith [hs.1]⟩)
  obtain ⟨s,hs,he,hn,hl⟩ := last_down (f := fun t => f (0-t)) (neg_lt_neg hab)
    (by simpa using hb) (by simpa using ha) hd'
  refine ⟨0-s,⟨by linarith [hs.2],by linarith [hs.1]⟩,he,neg_nonpos.mp hn,?_⟩
  intro u hu
  simpa using hl (-u) ⟨by linarith [hu.2],by linarith [hu.1]⟩

lemma excursion {m : ℝ} (ham : a < m) (hmb : m < b) (ha : c < f a)
    (hm : f m < c) (hb : c < f b) (hd : ∀ t ∈ Icc a b, HasDerivAt f (g t) t) :
    ∃ l ∈ Ioo a m, ∃ r ∈ Ioo m b, f l = c ∧ f r = c ∧ g l ≤ 0 ∧ 0 ≤ g r ∧
      ∀ t ∈ Ioo l r, f t < c := by
  obtain ⟨l,hl,hel,hgl,h₁⟩ := last_down ham ha hm
    (fun t ht => hd t ⟨ht.1,ht.2.trans hmb.le⟩)
  obtain ⟨r,hr,her,hgr,h₂⟩ := first_up hmb hm hb
    (fun t ht => hd t ⟨ham.le.trans ht.1,ht.2⟩)
  refine ⟨l,hl,r,hr,hel,her,hgl,hgr,fun t ht => ?_⟩
  rcases le_total t m with h|h
  · exact h₁ _ ⟨ht.1,h⟩
  · exact h₂ _ ⟨h,ht.2⟩

end CrossZero
