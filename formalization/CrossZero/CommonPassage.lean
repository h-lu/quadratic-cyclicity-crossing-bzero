module

public import CrossZero.SignedMotion

@[expose] public section

/-! One common passage interval for every finite set of closing turns.
Here both endpoints close; we do not assume that the arrival domain
has no other obstructions outside this interval. -/

noncomputable section
open Set Filter Topology
namespace CrossZero

variable {p : Params} {Γ₁ Γ₂ : Orbit} {σ Q : ℝ} {γ : ℝ → Plane}

lemma clear_of_bottom (hd : ∀ t ≥ 0, HasDerivAt γ ((σ • p.field).eval (γ t)) t)
    (h₀ : ¬ClosedBottom (γ 0)) (he : ∀ t ≥ 0, (γ t).1 = 0 → q (γ t) ≠ 1/2)
    {s : ℝ} (hs : 0 ≤ s) (hb : Bottom (γ s)) :
    ∃ t > 0, Bottom (γ t) ∧ ∀ u ∈ Ico 0 t, ¬ClosedBottom (γ u) := by
  let K := Icc 0 s ∩ γ ⁻¹' {z | ClosedBottom z}
  have hc : ContinuousOn γ (Icc 0 s) := fun t ht => (hd t ht.1).continuousAt.continuousWithinAt
  have hk : IsCompact K := isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_closedBottom) inter_subset_left
  obtain ⟨t,⟨ht,ht'⟩,hm⟩ := hk.exists_isLeast ⟨s,right_mem_Icc.mpr hs,hb.1,hb.2.le⟩
  change ClosedBottom (γ t) at ht'
  exact ⟨t,ht.1.lt_of_ne (by rintro rfl; exact h₀ ht'),⟨ht'.1,ht'.2.lt_of_ne (he t ht.1 ht'.1)⟩,
    fun u hu hb' => hu.2.not_ge (hm ⟨⟨hu.1,hu.2.le.trans ht.2⟩,hb'⟩)⟩

namespace Params

lemma bottom_of_excursion (hs : σ ≠ 0) (hδ : |p.δ| ≤ 1/16)
    (hd : ∀ t ≥ 0, HasDerivAt γ ((σ • p.field).eval (γ t)) t)
    (hm : ∀ t ≥ 0, q (γ t) = 1/2 → 4 < |(γ t).1|)
    {l r : ℝ} (hl : 0 < l) (hr : l < r) (hql : q (γ l) = 1/2) (hqr : q (γ r) = 1/2)
    (hvl : p.vel σ (γ l) ≤ 0) (hvr : 0 ≤ p.vel σ (γ r))
    (hq : ∀ t ∈ Ioo l r, q (γ t) < 1/2) :
    ∃ t > 0, Bottom (γ t) := by
  have hxl := hm l hl.le hql
  have hxr := hm r (hl.trans hr).le hqr
  have hc : ContinuousOn (fun t => (γ t).1) (Icc l r) :=
    fun t ht => (hd t (hl.le.trans ht.1)).continuousAt.fst.continuousWithinAt
  have hx : ∃ t ∈ Icc l r, (γ t).1 = 0 := by
    rw [vel,speed,hql] at hvl
    rw [vel,speed,hqr] at hvr
    obtain ⟨h₁,h₂⟩ := abs_le.mp hδ
    rcases hs.lt_or_gt with h|h
    · have hl' := nonneg_of_mul_nonpos_right hvl h
      have hr' := nonpos_of_mul_nonneg_right hvr h
      exact intermediate_value_Icc' hr.le hc (show (0:ℝ) ∈ Icc (γ r).1 (γ l).1 by
        rcases lt_abs.mp hxl with h'|h' <;> rcases lt_abs.mp hxr with h''|h'' <;>
          constructor <;> linarith)
    · have hl' := nonpos_of_mul_nonpos_right hvl h
      have hr' := nonneg_of_mul_nonneg_right hvr h
      exact intermediate_value_Icc hr.le hc (show (0:ℝ) ∈ Icc (γ l).1 (γ r).1 by
        rcases lt_abs.mp hxl with h'|h' <;> rcases lt_abs.mp hxr with h''|h'' <;>
          constructor <;> linarith)
  obtain ⟨t,ht,hx'⟩ := hx
  have ht' : t ∈ Ioo l r := ⟨ht.1.lt_of_ne (by intro e; rw [e,hx'] at hxl; norm_num at hxl),
    ht.2.lt_of_ne (by intro e; rw [← e,hx'] at hxr; norm_num at hxr)⟩
  exact ⟨t,hl.trans ht'.1,hx',hq t ht'⟩

theorem between_transverse :
    ∀ᶠ p : Params in 𝓝 0, ∀ Γ₁ Γ₂ : Orbit, IsPeriodicOrbit p.field Γ₁ →
      IsPeriodicOrbit p.field Γ₂ → 256 < Qmax Γ₁ → ∀ Q ∈ Ioo (Qmax Γ₁) (Qmax Γ₂),
      ∀ σ : ℝ, σ ≠ 0 → p.transShot σ Q := by
  filter_upwards [trapped,annulus_turns,box_interior,eventually_small,small_box_velocity]
    with p ht ha hi hs hv Γ₁ Γ₂ h₁ h₂ hh Q hQ σ hσ
  obtain ⟨γ,hz,hd,hK⟩ := ht Γ₁ Γ₂ h₁ h₂ hh Q hQ σ
  have h₀ : 0 < Q := by linarith [hQ.1]
  have hp (t) (ht : 0 ≤ t) := positive_filling h₂ (by linarith [hQ.2]) (hK t ht).1
  have hx (t) (ht : 0 ≤ t) (he : q (γ t) = 1/2) : 4 < |(γ t).1| :=
    lt_of_not_ge fun h => (hK t ht).2 (hi _ h₁ hh _ (by rw [he]; constructor <;> norm_num) h)
  have hacc (z) (he : z ∈ annulus Γ₁ Γ₂) (hz' : p.vel σ z = 0) :
      (q z < 1/2 ∧ 0 < p.acc σ z) ∨ (4 < q z ∧ p.acc σ z < 0) := by
    have hw := (mul_eq_zero.mp hz').resolve_left hσ
    have hq := positive_filling h₂ (by linarith [hQ.2]) he.1
    rw [acc,hw,mul_zero,add_zero]
    rcases ha Γ₁ Γ₂ h₁ h₂ hh (hQ.1.trans hQ.2).le _ he hw with ⟨e,hn⟩|⟨e,hn⟩
    · exact .inl ⟨e,mul_pos (sq_pos_of_ne_zero hσ) (mul_pos hn hq)⟩
    · exact .inr ⟨e,mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hσ)
        (mul_neg_of_neg_of_pos hn hq)⟩
  have hstart : 1/2 < q (γ 0) := by rw [hz,q_upperTurn]; linarith [hQ.1]
  obtain ⟨l,hl,r,hr,hql,hqr,hvl,hvr,hq⟩ := deep_excursion (compact_annulus h₂ Γ₁) hK hd hacc hstart
  obtain ⟨s,hs',hb⟩ := bottom_of_excursion hσ hs.2.2.2.2 hd hx hl hr hql hqr hvl hvr hq
  obtain ⟨t,ht',hb',hn⟩ := clear_of_bottom hd (fun h => hstart.not_ge h.2)
    (fun t ht he he' => by have h := hx t ht he'; rw [he] at h; norm_num at h) hs'.le hb
  have hseg : Segment (σ • p.field) γ t := fun u hu => hd u hu.1
  have hhit : FirstHit (σ • p.field) (upperTurn p.δ Q) Bottom t (γ t) :=
    ⟨ht',hb',γ,hseg,hz,rfl,fun u hu he => hn _ ⟨hu.1.le,hu.2⟩ ⟨he.1,he.2.le⟩⟩
  refine ⟨h₀.ne',hσ,⟨t,ht',γ,hseg,hz,hb',hn⟩,?_⟩
  rw [shot,hhit.eq_hit]
  exact hv _ (by rw [hb'.1]; norm_num) ⟨(hp t ht'.le).le,hb'.2.le⟩

/-- The common interval actually used for counting. Its endpoints
are arbitrary high closing turns of the same field. -/
theorem common_passage :
    ∀ᶠ p : Params in 𝓝 0, ∀ a b : ℝ, 256 < a → a ≤ b → p.root a → p.root b →
      ∀ Q ∈ Icc a b, p.openTurn Q := by
  filter_upwards [between_transverse,high_open,eventually_revG] with p ht ho hg a b ha hab hr hs Q hQ
  rcases hQ.1.eq_or_lt with e|hl
  · rw [← e]
    exact ho _ (by linarith) hr
  rcases hQ.2.eq_or_lt with e|hu
  · rw [e]
    exact ho _ (by linarith) hs
  obtain ⟨Γ₁,⟨h₁,rfl⟩,_⟩ := hr.periodic (by linarith)
  obtain ⟨Γ₂,⟨h₂,rfl⟩,_⟩ := hs.periodic (by linarith)
  have h := ht Γ₁ Γ₂ h₁ h₂ ha Q ⟨hl,hu⟩
  exact ⟨⟨by linarith,high_negative hg (by linarith) hu.le hs.1.2⟩,h _ one_ne_zero,
    h _ (by norm_num)⟩

end Params
end CrossZero
