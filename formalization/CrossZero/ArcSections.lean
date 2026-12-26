module

public import CrossZero.Escape

@[expose] public section

/-! Horizontal levels of an actual orbit and the x=0 section below the centre. -/

noncomputable section
open Filter Set Topology
namespace CrossZero

variable {p : Params} {Γ : Orbit} {γ : ℝ → Plane} {T m a : ℝ}

lemma IsMinimalPeriodParam.mem {X : QuadField} (h : IsMinimalPeriodParam X Γ γ T) (t : ℝ) :
    γ t ∈ Γ := h.2.2.2.1.symm ▸ mem_range_self t

lemma IsMinimalPeriodParam.continuous {X : QuadField} (h : IsMinimalPeriodParam X Γ γ T) :
    Continuous γ := continuous_iff_continuousAt.mpr fun t => (h.2.1 t).continuousAt

lemma IsMinimalPeriodParam.cover {X : QuadField} (h : IsMinimalPeriodParam X Γ γ T)
    {z : Plane} (hz : z ∈ Γ) : ∃ t ∈ Ico 0 T, γ t = z := by
  rw [h.2.2.2.1] at hz
  obtain ⟨u,rfl⟩ := hz
  obtain ⟨t,ht,he⟩ := (show Function.Periodic γ T from h.2.2.1).exists_mem_Ico h.1 u 0
  rw [zero_add] at ht
  exact ⟨t,ht,he.symm⟩

lemma IsMinimalPeriodParam.at_period {X : QuadField} (h : IsMinimalPeriodParam X Γ γ T) :
    γ T = γ 0 := by simpa using h.2.2.1 0

/-- A pair of arcs specified only by the ODE and the ordering of heights
and velocities over one minimal period. -/
def UpperStart (p : Params) (Γ : Orbit) (γ : ℝ → Plane) (T m : ℝ) : Prop :=
  IsMinimalPeriodParam p.field Γ γ T ∧ m ∈ Ioo 0 T ∧
    (∀ t ∈ Ioo 0 m, speed p.δ (γ t) < 0) ∧ (∀ t ∈ Ioo m T, 0 < speed p.δ (γ t)) ∧
    StrictAntiOn (fun t => q (γ t)) (Icc 0 m) ∧ StrictMonoOn (fun t => q (γ t)) (Icc m T)

theorem exists_upperStart (hΓ : IsPeriodicOrbit p.field Γ) (hp : ∀ z ∈ Γ, 0 < q z) :
    ∃ γ T m, UpperStart p Γ γ T m := by
  obtain ⟨z,hz,hmax⟩ := (periodicOrbit_isCompact hΓ).exists_isMaxOn hΓ.nonempty
    continuous_q.continuousOn
  obtain ⟨γ,T,he,hγ⟩ := exists_isMinimalPeriodParam hΓ z hz
  subst z
  obtain ⟨m,hm,_,h1,h2,h3,h4⟩ := two_arcs hγ hp hmax
  exact ⟨γ,T,m,hγ,hm,h1,h2,h3,h4⟩

namespace UpperStart

theorem extrema (h : UpperStart p Γ γ T m) :
    IsMinOn q Γ (γ m) ∧ IsMaxOn q Γ (γ 0) := by
  obtain ⟨hγ,hm,_,_,hl,hr⟩ := h
  have aux (z : Plane) (hz : z ∈ Γ) : q (γ m) ≤ q z ∧ q z ≤ q (γ 0) := by
    obtain ⟨t,ht,rfl⟩ := hγ.cover hz
    rcases le_total t m with htm|htm
    · have ht' : t ∈ Icc 0 m := ⟨ht.1,htm⟩
      exact ⟨hl.antitoneOn ht' (right_mem_Icc.mpr hm.1.le) htm,
        hl.antitoneOn (left_mem_Icc.mpr hm.1.le) ht' ht.1⟩
    · have ht' : t ∈ Icc m T := ⟨htm,ht.2.le⟩
      refine ⟨hr.monotoneOn (left_mem_Icc.mpr hm.2.le) ht' htm,?_⟩
      rw [← hγ.at_period]
      exact hr.monotoneOn ht' (right_mem_Icc.mpr hm.2.le) ht.2.le
  exact ⟨fun z hz => (aux z hz).1,fun z hz => (aux z hz).2⟩

/-- Both arc times at a prescribed intermediate height, with actual time
intervals for the portions below and above it. -/
theorem times (h : UpperStart p Γ γ T m) (ha : q (γ m) < a) (hb : a < q (γ 0)) :
    ∃ l ∈ Ioo 0 m, ∃ r ∈ Ioo m T,
      q (γ l) = a ∧ q (γ r) = a ∧
      speed p.δ (γ l) < 0 ∧ 0 < speed p.δ (γ r) ∧
      (∀ t ∈ Icc 0 T, q (γ t) ≤ a ↔ t ∈ Icc l r) ∧
      (∀ t ∈ Icc (r-T) l, a ≤ q (γ t)) := by
  obtain ⟨hγ,hm,hneg,hpos,hl,hr⟩ := h
  have hcont := continuous_q.comp hγ.continuous
  obtain ⟨l,hlm,hel⟩ := intermediate_value_Icc' hm.1.le hcont.continuousOn
    (show a ∈ Icc (q (γ m)) (q (γ 0)) from ⟨ha.le,hb.le⟩)
  have hb' : a < q (γ T) := by rwa [hγ.at_period]
  obtain ⟨r,hrm,her⟩ := intermediate_value_Icc hm.2.le hcont.continuousOn
    (show a ∈ Icc (q (γ m)) (q (γ T)) from ⟨ha.le,hb'.le⟩)
  change q (γ l) = a at hel
  change q (γ r) = a at her
  have hl' : l ∈ Ioo 0 m := ⟨hlm.1.lt_of_ne (by intro e; rw [e,hel] at hb; exact hb.false),
    hlm.2.lt_of_ne (by intro e; rw [← e,hel] at ha; exact ha.false)⟩
  have hr' : r ∈ Ioo m T := ⟨hrm.1.lt_of_ne (by intro e; rw [e,her] at ha; exact ha.false),
    hrm.2.lt_of_ne (by intro e; rw [← e,her] at hb'; exact hb'.false)⟩
  refine ⟨l,hl',r,hr',hel,her,hneg l hl',hpos r hr',?_,?_⟩
  · intro t ht
    rcases le_total t m with htm|htm
    · have ht' : t ∈ Icc 0 m := ⟨ht.1,htm⟩
      constructor
      · intro hq
        exact ⟨(hl.le_iff_ge ht' hlm).mp (hq.trans_eq hel.symm),htm.trans hrm.1⟩
      · intro hi
        exact (hl.antitoneOn hlm ht' hi.1).trans_eq hel
    · have ht' : t ∈ Icc m T := ⟨htm,ht.2⟩
      constructor
      · intro hq
        exact ⟨hlm.2.trans htm,(hr.le_iff_le ht' hrm).mp (hq.trans_eq her.symm)⟩
      · intro hi
        exact (hr.monotoneOn ht' hrm hi.2).trans_eq her
  · intro t ht
    rcases le_total 0 t with h₀ | h₀
    · exact hel.symm.trans_le (hl.antitoneOn ⟨h₀,ht.2.trans hlm.2⟩ hlm ht.2)
    · have ht' : r ≤ t + T := by linarith [ht.1]
      rw [← hγ.2.2.1 t]
      exact her.symm.trans_le (hr.monotoneOn hrm ⟨hrm.1.trans ht',by linarith⟩ ht')

end UpperStart

/-- Two distinct upward crossings force a downward or stationary crossing. -/
lemma unique_up_crossing {f g : ℝ → ℝ} {a b : ℝ} (hd : ∀ t, HasDerivAt f (g t) t)
    (hs : ∀ t ∈ Icc a b, f t = 0 → 0 < g t) {s t : ℝ}
    (h₁ : s ∈ Icc a b) (h₂ : t ∈ Icc a b) (h₃ : f s = 0) (h₄ : f t = 0) : s = t := by
  have aux (s t : ℝ) (hs' : s ∈ Icc a b) (ht' : t ∈ Icc a b)
      (h₅ : f s = 0) (h₆ : f t = 0) (hst : s < t) : False := by
    obtain ⟨u,hu,hu'⟩ := ((Chords.signs_of_deriv_pos (hd s) (hs s hs' h₅)).2.and
      (eventually_mem_set.mpr (Ioo_mem_nhdsGT hst))).exists
    obtain ⟨w,hw,hw'⟩ := ((Chords.signs_of_deriv_pos (hd t) (hs t ht' h₆)).1.and
      (eventually_mem_set.mpr (Ioo_mem_nhdsLT hu'.2))).exists
    rw [h₅] at hu
    rw [h₆] at hw
    obtain ⟨r,hr,he,hg⟩ := Chords.descending hd hw'.1 hu hw
    exact hg.not_gt (hs r ⟨hs'.1.trans (hu'.1.trans hr.1).le,(hr.2.trans hw'.2).le.trans ht'.2⟩ he)
  exact le_antisymm (le_of_not_gt (aux t s h₂ h₁ h₄ h₃)) (le_of_not_gt (aux s t h₁ h₂ h₃ h₄))

end CrossZero
