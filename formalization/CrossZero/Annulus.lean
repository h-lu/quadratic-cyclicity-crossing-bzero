module

public import CrossZero.LowRegion

@[expose] public section

/-! Sign information throughout the compact region between closed shots.
The filling is defined using the original plane coordinates. -/

noncomputable section
open Filter Set Topology
namespace CrossZero

def annulus (Γ₁ Γ₂ : Orbit) : Orbit := filling Γ₂ ∩ (interior (filling Γ₁))ᶜ

variable {p : Params} {Γ Γ₁ Γ₂ : Orbit} {z : Plane} {Q : ℝ}

lemma filling_height (hz : z ∈ filling Γ) : ∃ u ∈ Γ, q u = q z := by
  obtain ⟨u,hu,_,_,he,_⟩ := hz
  exact ⟨u,hu,he⟩

lemma height_le_max (hΓ : IsPeriodicOrbit p.field Γ) (hz : z ∈ filling Γ) :
    q z ≤ Qmax Γ := by
  obtain ⟨u,hu,he⟩ := filling_height hz
  obtain ⟨_,_,he',hm⟩ := hΓ.max_spec
  exact he.symm.trans_le ((hm hu).trans_eq he')

lemma positive_filling (hΓ : IsPeriodicOrbit p.field Γ) (hh : 0 < Qmax Γ)
    (hz : z ∈ filling Γ) : 0 < q z := by
  obtain ⟨u,hu,he⟩ := filling_height hz
  exact (hΓ.q_pos_of_high (hΓ.above_iff.mpr hh) _ hu).trans_eq he

lemma mem_filling {w : Plane} (hw : w ∈ Γ) : w ∈ filling Γ :=
  ⟨w,hw,w,hw,rfl,rfl,le_rfl,le_rfl⟩

lemma turn_mem_filling (hΓ : IsPeriodicOrbit p.field Γ) (hp : ∀ z ∈ Γ, 0 < q z)
    {u : Plane} (hu : u ∈ Γ) (hlo : q u ≤ Q) (hhi : Q ≤ Qmax Γ) :
    upperTurn p.δ Q ∈ filling Γ := by
  obtain ⟨γ,T,m,h⟩ := exists_upperStart hΓ hp
  have hq := (hp _ hu).trans_le hlo
  obtain ⟨w,hw,he,hm⟩ := hΓ.max_spec
  have ha := (h.extrema.1 hu).trans hlo
  have hb := hhi.trans (he.symm.trans_le (h.extrema.2 hw))
  rcases ha.eq_or_lt with e|ha'
  · have hs : speed p.δ (γ m) = 0 := q_turn_eq hΓ (h.1.mem m) (.inr h.extrema.1)
    have heq := eq_of_q_speed (hp _ (h.1.mem m)).ne'
      (e.trans (q_upperTurn p.δ Q).symm) (hs.trans (speed_upperTurn _ hq.ne').symm)
    rw [← heq]
    exact mem_filling (h.1.mem m)
  rcases hb.eq_or_lt with e|hb'
  · rw [e,← eq_upperTurn hΓ (h.1.mem 0) h.extrema.2]
    exact mem_filling (h.1.mem 0)
  obtain ⟨l,_,r,_,hl,hr,hlv,hrv,_⟩ := h.times ha' hb'
  refine ⟨_,h.1.mem l,_,h.1.mem r,hl.trans (q_upperTurn _ _).symm,
    hr.trans (q_upperTurn _ _).symm,?_,?_⟩
  · rw [speed,hl] at hlv
    exact (le_div_iff₀ hq).mpr (by linarith)
  · rw [speed,hr] at hrv
    exact (div_le_iff₀ hq).mpr (by linarith)

namespace Params

theorem low_positive :
    ∀ᶠ p : Params in 𝓝 0, ∀ Γ : Orbit, IsPeriodicOrbit p.field Γ → 64 < Qmax Γ →
      ∀ z ∈ filling Γ, q z ≤ 1/2 → 0 < p.Gq (q z) := by
  have h₁ : ∀ᶠ p : Params in 𝓝 0, 0 < p.Gq (1/2) := by
    have hc : Continuous (fun p : Params => p.Gq (1/2)) := by
      unfold Gq G B k α b δ
      fun_prop
    exact continuousAt_const.eventually_lt hc.continuousAt (by norm_num [Gq,G,B,k,α,b,δ])
  filter_upwards [no_low_eq,h₁] with p he hp Γ hΓ hh z hz hle
  have hh' : 0 < Qmax Γ := by linarith
  have hq := positive_filling hΓ hh' hz
  have hpos := hΓ.q_pos_of_high (hΓ.above_iff.mpr hh')
  obtain ⟨u,hu,heu⟩ := filling_height hz
  by_contra! hn
  have hc : ContinuousOn p.Gq (Icc (q z) (1/2)) := by
    unfold Gq G
    fun_prop (disch := intro t ht; have := hq.trans_le ht.1; positivity)
  obtain ⟨t,ht,ht'⟩ := intermediate_value_Icc hle hc (show 0 ∈ Icc _ _ from ⟨hn,hp.le⟩)
  have hmem := turn_mem_filling hΓ hpos hu (heu.trans_le ht.1) (ht.2.trans (by linarith))
  exact he Γ hΓ _ hmem (by rw [q_upperTurn]; exact ⟨hq.trans_le ht.1,ht.2⟩)
    (by rw [p.eval_turn (hq.trans_le ht.1).ne',ht']; rfl)

/-- The central rectangle is strictly inside each high periodic image. -/
theorem box_interior :
    ∀ᶠ p : Params in 𝓝 0, ∀ Γ : Orbit, IsPeriodicOrbit p.field Γ → 256 < Qmax Γ →
      ∀ z : Plane, q z ∈ Icc (1/4) 4 → |z.1| ≤ 4 → z ∈ interior (filling Γ) := by
  have hR : (1:ℝ) ≤ 4 := by norm_num
  filter_upwards [escape hR,level_arcs hR] with p he ha Γ hΓ hh z hq hx
  have hh' : Above Γ (16*(4:ℝ)^2) := hΓ.above_iff.mpr (by norm_num; exact hh)
  obtain ⟨hp,_,hv⟩ := he Γ hΓ hh'
  obtain ⟨γ,T,m,h⟩ := exists_upperStart hΓ hp
  obtain ⟨l,_,r,_,hl,hr,hlx,hrx,_⟩ := ha Γ hΓ hh' γ T m h _ hq
  obtain ⟨hl',hr'⟩ := abs_le.mp hx
  refine filling_interior hΓ hp ⟨_,h.1.mem l,_,h.1.mem r,hl,hr,
    hlx.le.trans hl',hr'.trans hrx.le⟩ ?_
  intro hz
  rcases hv _ hz hq with h|h <;> linarith [h.2]

theorem annulus_turns :
    ∀ᶠ p : Params in 𝓝 0, ∀ Γ₁ Γ₂ : Orbit, IsPeriodicOrbit p.field Γ₁ →
      IsPeriodicOrbit p.field Γ₂ → 256 < Qmax Γ₁ → Qmax Γ₁ ≤ Qmax Γ₂ →
      ∀ z ∈ annulus Γ₁ Γ₂, speed p.δ z = 0 →
        (q z < 1/2 ∧ 0 < (p.field.eval z).1) ∨ (4 < q z ∧ (p.field.eval z).1 < 0) := by
  filter_upwards [low_positive,box_interior,eventually_revG,eventually_small] with
    p hlo hi hg hs Γ₁ Γ₂ h₁ h₂ hh hle z hz hv
  have hh' : 0 < Qmax Γ₂ := by linarith
  have hp := positive_filling h₂ hh' hz.1
  rw [p.on_turn hp.ne' hv]
  by_cases h : q z < 1/2
  · exact .inl ⟨h,hlo _ h₂ (by linarith) _ hz.1 h.le⟩
  have hq : 4 < q z := by
    by_contra! hn
    have hm := hi _ h₁ hh z ⟨by linarith,hn⟩
    apply hz.2
    apply hm
    have he : z.1 = -p.δ / q z := (eq_div_iff hp.ne').mpr (eq_neg_of_add_eq_zero_left hv)
    rw [he,abs_div,abs_neg,abs_of_pos hp,div_le_iff₀ hp]
    linarith [hs.2.2.2.2]
  exact .inr ⟨hq,high_negative hg hq.le (height_le_max h₂ hz.1) (h₂.regular_max hh').2⟩

end Params
end CrossZero
