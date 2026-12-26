module

public import CrossZero.Turns

@[expose] public section

/-!
Equal-height chords of a simple phase portrait.

For a single trip starting at the strict maximum, shift time by s.
At any bad chord f(t)=f(t+s) with f'(t)>f'(t+s), the intermediate
value theorem extends the chord to slightly larger s. Compactness then
rules out all bad chords, since the ends of a nearly full-period chord
have derivatives of the opposite order. This avoids a Jordan curve
argument and works with actual ODE parametrizations.
-/

noncomputable section
open Filter Set Topology
namespace CrossZero

namespace Chords

variable {f g : ℝ → ℝ} {t s T : ℝ}

lemma signs_of_deriv_pos {d : ℝ} (h : HasDerivAt f d t) (hd : 0 < d) :
    (∀ᶠ y in 𝓝[<] t, f y < f t) ∧ (∀ᶠ y in 𝓝[>] t, f t < f y) := by
  obtain ⟨hl,hr⟩ := hasDerivAt_iff_tendsto_slope_left_right.mp h
  constructor
  · filter_upwards [hl.eventually (lt_mem_nhds hd), self_mem_nhdsWithin] with y hy hyt
    change y < t at hyt
    rw [slope_def_field] at hy
    exact sub_neg.mp ((div_pos_iff.mp hy).resolve_left fun h => (sub_neg.mpr hyt).not_ge h.2.le).1
  · filter_upwards [hr.eventually (lt_mem_nhds hd), self_mem_nhdsWithin] with y hy hty
    change t < y at hty
    rw [slope_def_field] at hy
    exact sub_pos.mp ((div_pos_iff.mp hy).resolve_right fun h => (sub_pos.mpr hty).not_ge h.2.le).1

lemma signs_of_deriv_neg {d : ℝ} (h : HasDerivAt f d t) (hd : d < 0) :
    (∀ᶠ y in 𝓝[<] t, f t < f y) ∧ (∀ᶠ y in 𝓝[>] t, f y < f t) := by
  simpa only [Pi.neg_apply,neg_lt_neg_iff] using signs_of_deriv_pos h.neg (neg_pos.mpr hd)

private lemma extend {D : ℝ} (h : ∀ t, HasDerivAt f (g t) t) (hc : Continuous g)
    (ht : 0 < t) (hts : t+s < T) (hD : s < D)
    (he : f t = f (t+s)) (hb : g (t+s) < g t) :
    ∃ r ∈ Ioo s D, ∃ u, 0 < u ∧ u+r < T ∧ f u = f (u+r) ∧ g (u+r) < g u := by
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun x => (h x).continuousAt
  have hprod : ∀ᶠ p : ℝ × ℝ in 𝓝 (s,t),
      0 < p.2 ∧ p.2+p.1 < T ∧ g (p.2+p.1) < g p.2 := by
    exact (continuousAt_snd.eventually (lt_mem_nhds ht)).and
      (((continuousAt_snd.add continuousAt_fst).eventually (gt_mem_nhds hts)).and
        (show ∀ᶠ p : ℝ × ℝ in 𝓝 (s,t), g (p.2+p.1) < g p.2 from
          (show Continuous (fun p : ℝ × ℝ => g p.2 - g (p.2+p.1)) by fun_prop).continuousAt.eventually
            (lt_mem_nhds (sub_pos.mpr hb)) |>.mono fun p hp => sub_pos.mp hp))
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp hprod
  obtain ⟨l,r,⟨hlt,htr⟩,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hV
  have hd : HasDerivAt (fun y => f y - f (y+s)) (g t - g (t+s)) t :=
    (h t).sub ((h (t+s)).comp_add_const t s)
  obtain ⟨hl,hr⟩ := signs_of_deriv_pos hd (sub_pos.mpr hb)
  obtain ⟨a,ha,hat⟩ := (hl.and (eventually_mem_set.mpr (Ioo_mem_nhdsLT hlt))).exists
  obtain ⟨b,hb',htb⟩ := (hr.and (eventually_mem_set.mpr (Ioo_mem_nhdsGT htr))).exists
  rw [he,sub_self] at ha hb'
  have h1 : Continuous (fun u => f a - f (a+u)) := by fun_prop
  have h2 : Continuous (fun u => f b - f (b+u)) := by fun_prop
  have hevent : ∀ᶠ u in 𝓝[>] s, u ∈ U ∧ u ∈ Ioo s D ∧ f a - f (a+u) < 0 ∧ 0 < f b - f (b+u) :=
    (eventually_mem_set.mpr (mem_nhdsWithin_of_mem_nhds hU)).and
      ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hD)).and
        (((h1.continuousAt.eventually (gt_mem_nhds ha)).and
          (h2.continuousAt.eventually (lt_mem_nhds hb'))).filter_mono nhdsWithin_le_nhds))
  obtain ⟨u,hu,huD,hau,hbu⟩ := hevent.exists
  have hab : a < b := hat.2.trans htb.1
  have hc' : Continuous (fun x => f x - f (x+u)) := by fun_prop
  obtain ⟨c,hc,hec⟩ := intermediate_value_Icc hab.le hc'.continuousOn
    (show (0:ℝ) ∈ Icc (f a - f (a+u)) (f b - f (b+u)) from ⟨hau.le,hbu.le⟩)
  have hcv := hsub (show c ∈ Ioo l r from ⟨hat.1.trans_le hc.1,hc.2.trans_lt htb.2⟩)
  obtain ⟨h₀,h₁,h₂⟩ := hUV (show (u,c) ∈ U ×ˢ V from ⟨hu,hcv⟩)
  exact ⟨u,huD,c,h₀,h₁,sub_eq_zero.mp hec,h₂⟩

/-- The two occurrences of a level have increasing slopes in time order.
The noncollision hypothesis only concerns equal values at *different* times. -/
theorem ordered (h : ∀ t, HasDerivAt f (g t) t) (hc : Continuous g)
    (he : f T = f 0)
    (hm : ∀ t ∈ Ioo 0 T, f t < f 0)
    (hi : ∀ t u, 0 < t → t < u → u < T → f t = f u → g t ≠ g u)
    (h₀ : ∀ᶠ t in 𝓝[>] (0:ℝ), g t < 0)
    (h₁ : ∀ᶠ t in 𝓝[<] T, 0 < g t)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < T) (heq : f a = f b) :
    g a < g b := by
  by_contra! hbad
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun x => (h x).continuousAt
  obtain ⟨l,hl,hl'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp h₀
  obtain ⟨r,hr,hr'⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp h₁
  change 0 < l at hl
  change r < T at hr
  let D := max (b-a) (max (T-l) r)
  have hD : D < T := max_lt (by linarith) (max_lt (by linarith) hr)
  have hD₀ : b-a ≤ D := le_max_left _ _
  have hD₁ : T-l ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hD₂ : r ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  let S : Set (ℝ × ℝ) :=
    (Icc (b-a) D ×ˢ Icc 0 T) ∩
      {p | p.2 + p.1 ≤ T ∧ f p.2 = f (p.2+p.1) ∧ g (p.2+p.1) ≤ g p.2}
  have hS : IsCompact S := by
    refine (isCompact_Icc.prod isCompact_Icc).inter_right ?_
    exact (isClosed_le (continuous_snd.add continuous_fst) continuous_const).inter
      ((isClosed_eq (hfc.comp continuous_snd)
        (hfc.comp (continuous_snd.add continuous_fst))).inter
        (isClosed_le (hc.comp (continuous_snd.add continuous_fst)) (hc.comp continuous_snd)))
  have hn : S.Nonempty := by
    refine ⟨(b-a,a),⟨⟨le_rfl,hD₀⟩,ha.le,hab.le.trans hb.le⟩,?_⟩
    change a+(b-a) ≤ T ∧ f a = f (a+(b-a)) ∧ g (a+(b-a)) ≤ g a
    rw [show a+(b-a)=b by ring]
    exact ⟨hb.le,heq,hbad⟩
  obtain ⟨⟨s,t⟩,⟨⟨⟨hs,hsD⟩,ht,htT⟩,hst,hef,hge⟩,hmax⟩ :=
    hS.exists_isMaxOn hn continuous_fst.continuousOn
  change b-a ≤ s at hs
  change s ≤ D at hsD
  change 0 ≤ t at ht
  change t ≤ T at htT
  change t+s ≤ T at hst
  change f t = f (t+s) at hef
  change g (t+s) ≤ g t at hge
  have hs0 : 0 < s := by linarith
  have ht0 : 0 < t := by
    refine lt_of_le_of_ne ht ?_
    rintro hzero
    rw [← hzero,zero_add] at hef
    exact (hm s ⟨hs0,hsD.trans_lt hD⟩).ne hef.symm
  have hst' : t+s < T := by
    refine lt_of_le_of_ne hst ?_
    intro eq
    rw [eq,he] at hef
    exact (hm t ⟨ht0,by linarith⟩).ne hef
  have hD' : s < D := by
    refine lt_of_le_of_ne hsD ?_
    intro eq
    have hh : g t < 0 := hl' ⟨ht0,by linarith⟩
    have hh' : 0 < g (t+s) := hr' ⟨by linarith,hst'⟩
    exact (hh.trans hh').not_ge hge
  have hgt := lt_of_le_of_ne hge (Ne.symm (hi t (t+s) ht0 (by linarith) hst' hef))
  obtain ⟨u,hu,v,hv,hvu,he',hg'⟩ := extend h hc ht0 hst' hD' hef hgt
  have hmem : (u,v) ∈ S :=
    ⟨⟨⟨hs.trans hu.1.le,hu.2.le⟩,hv.le,show v ≤ T by linarith [hu.1]⟩,hvu.le,he',hg'.le⟩
  exact hu.1.not_ge (hmax hmem)

/-- A crossing from above to below, allowing a stationary contact. -/
lemma descending {a b c : ℝ} (h : ∀ t, HasDerivAt f (g t) t)
    (hab : a < b) (ha : c < f a) (hb : f b < c) :
    ∃ t ∈ Ioo a b, f t = c ∧ g t ≤ 0 := by
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun x => (h x).continuousAt
  let S := Icc a b ∩ {x | f x = c}
  have hk : IsCompact S := isCompact_Icc.inter_right (isClosed_eq hf continuous_const)
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc' hab.le hf.continuousOn
    (show c ∈ Icc (f b) (f a) from ⟨hb.le,ha.le⟩)
  obtain ⟨t,⟨⟨hat,htb⟩,ht⟩,hg⟩ := hk.exists_isGreatest ⟨s,hs,he⟩
  change f t = c at ht
  have ht' : t < b := htb.lt_of_ne fun he => hb.ne (he ▸ ht)
  refine ⟨t,⟨hat.lt_of_ne (fun he => ha.ne' (he.symm ▸ ht)), ht'⟩,ht,?_⟩
  by_contra! hpos
  obtain ⟨u,hu,htu⟩ := ((signs_of_deriv_pos (h t) hpos).2.and
    (eventually_mem_set.mpr (Ioo_mem_nhdsGT ht'))).exists
  obtain ⟨r,hr,hrc⟩ := intermediate_value_Icc' htu.2.le hf.continuousOn
    (show c ∈ Icc (f b) (f u) from ⟨hb.le,ht ▸ hu.le⟩)
  have hmem : r ∈ S := ⟨⟨by linarith [htu.1,hr.1], hr.2⟩,hrc⟩
  exact (htu.1.trans_le hr.1).not_ge (hg hmem)

/-- Split the actual time interval into two strictly monotone pieces.
Nondegeneracy is required only at stationary points. -/
theorem split (h : ∀ t, HasDerivAt f (g t) t) (hc : Continuous g)
    (hT : 0 < T) (he : f T = f 0)
    (hm : ∀ t ∈ Ioo 0 T, f t < f 0)
    (hi : ∀ t u, 0 < t → t < u → u < T → f t = f u → g t ≠ g u)
    (h₀ : ∀ᶠ t in 𝓝[>] (0:ℝ), g t < 0)
    (h₁ : ∀ᶠ t in 𝓝[<] T, 0 < g t)
    (hr : ∀ t ∈ Ioo 0 T, g t = 0 → ∃ d ≠ 0, HasDerivAt g d t) :
    ∃ m ∈ Ioo 0 T, g m = 0 ∧
      (∀ t ∈ Ioo 0 m, g t < 0) ∧ (∀ t ∈ Ioo m T, 0 < g t) ∧
      StrictAntiOn f (Icc 0 m) ∧ StrictMonoOn f (Icc m T) := by
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun x => (h x).continuousAt
  have horder := @ordered f g T h hc he hm hi h₀ h₁
  obtain ⟨m,hmem,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hT.le) hfc.continuousOn
  obtain ⟨x,hx,hx'⟩ := exists_between hT
  have hl := (hmin (show x ∈ Icc 0 T from ⟨hx.le,hx'.le⟩)).trans_lt (hm x ⟨hx,hx'⟩)
  have hm0 : 0 < m := hmem.1.lt_of_ne fun eq => hl.ne (congrArg f eq.symm)
  have hmT : m < T := hmem.2.lt_of_ne fun eq => hl.ne ((congrArg f eq).trans he)
  have hg : g m = 0 := (hmin.isLocalMin (Icc_mem_nhds hm0 hmT)).hasDerivAt_eq_zero (h m)
  have hleft (t : ℝ) (ht : t ∈ Ioo 0 m) : g t ≤ 0 := by
    by_contra! ht'
    have hlt := hmin (show t ∈ Icc 0 T from ⟨ht.1.le,(ht.2.trans hmT).le⟩)
    have hlt' : f m < f t := hlt.lt_of_ne fun eq =>
      ht'.not_ge (by simpa [hg] using (horder ht.1 ht.2 hmT eq.symm).le)
    obtain ⟨u,hu,htu⟩ := ((signs_of_deriv_pos (h t) ht').2.and
      (eventually_mem_set.mpr (Ioo_mem_nhdsGT ht.2))).exists
    obtain ⟨r,hr,he,hr'⟩ := descending h htu.2 hu hlt'
    have := horder ht.1 (htu.1.trans hr.1) (hr.2.trans hmT) he.symm
    exact ht'.not_ge (this.le.trans hr')
  have hright (t : ℝ) (ht : t ∈ Ioo m T) : 0 ≤ g t := by
    by_contra! ht'
    have hlt := hmin (show t ∈ Icc 0 T from ⟨(hm0.trans ht.1).le,ht.2.le⟩)
    have hlt' : f m < f t := hlt.lt_of_ne fun eq =>
      ht'.not_ge (by simpa [hg] using (horder hm0 ht.1 ht.2 eq).le)
    obtain ⟨u,hu,htu⟩ := ((signs_of_deriv_neg (h t) ht').1.and
      (eventually_mem_set.mpr (Ioo_mem_nhdsLT ht.1))).exists
    obtain ⟨r,hr,he,hr'⟩ := descending (f := fun s => -f s) (g := fun s => -g s)
      (fun s => (h s).neg) htu.1 (neg_lt_neg hlt') (neg_lt_neg hu)
    have hgt := horder (hm0.trans hr.1) (hr.2.trans htu.2) ht.2 (neg_inj.mp he)
    exact ht'.not_ge ((neg_nonpos.mp hr').trans hgt.le)
  have hneg (t : ℝ) (ht : t ∈ Ioo 0 m) : g t < 0 := by
    refine (hleft t ht).lt_of_ne ?_
    intro eq
    obtain ⟨d,hd,hd'⟩ := hr t ⟨ht.1, ht.2.trans hmT⟩ eq
    have hmax : IsLocalMax g t := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
      exact (hleft u hu).trans_eq eq.symm
    exact hd (hmax.hasDerivAt_eq_zero hd')
  have hpos (t : ℝ) (ht : t ∈ Ioo m T) : 0 < g t := by
    refine (hright t ht).lt_of_ne ?_
    intro eq
    obtain ⟨d,hd,hd'⟩ := hr t ⟨hm0.trans ht.1,ht.2⟩ eq.symm
    have hmin' : IsLocalMin g t := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
      exact eq.symm.trans_le (hright u hu)
    exact hd (hmin'.hasDerivAt_eq_zero hd')
  refine ⟨m,⟨hm0,hmT⟩,hg,hneg,hpos,?_,?_⟩
  · apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hfc.continuousOn
    rw [interior_Icc]
    intro t ht
    rw [(h t).deriv]
    exact hneg t ht
  · apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hfc.continuousOn
    rw [interior_Icc]
    intro t ht
    rw [(h t).deriv]
    exact hpos t ht

end Chords
end CrossZero
