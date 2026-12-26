module

public import CrossZero.TwinDichotomy

@[expose] public section

/-! A logarithmic lower bound from a linear numerator and
two denominators vanishing at least linearly towards the cut.
No inversion of the slow maps or pole subtraction is required. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.UpperArc.Twin
open Horizontal
variable {s y η d m C L : ℝ}

def Climb (f : ℝ → ℝ) (s y η d : ℝ) := ∀ t ∈ Icc s y,
    ∃ v, HasDerivAt f v t ∧ 0 ≤ v ∧ (t ≤ y-η → d/(y-t) ≤ v)

lemma Climb.lower {f : ℝ → ℝ} (h : Climb f s y η d) (hη : 0 < η) (hs : s ≤ y-η) :
    d*(Real.log (y-s)-Real.log η) ≤ f y-f s := by
  have h₀ : y-η ≤ y := sub_le_self _ hη.le
  have hm : MonotoneOn f (Icc s y) := by
    apply closed_monotone
    intro t ht
    obtain ⟨v,hv,hp,_⟩ := h t ht
    exact ⟨v,hv,hp⟩
  have hl := hm ⟨hs,h₀⟩ (right_mem_Icc.mpr (hs.trans h₀)) h₀
  have hc : MonotoneOn (fun t => f t+d*Real.log (y-t)) (Icc s (y-η)) := by
    apply closed_monotone
    intro t ht
    obtain ⟨v,hv,_,he⟩ := h t (Icc_subset_Icc_right h₀ ht)
    have hp : 0 < y-t := by linarith [ht.2]
    have hd := (((hasDerivAt_id' t).const_sub y).log hp.ne').const_mul d
    refine ⟨_,hv.add hd,?_⟩
    rw [neg_div,mul_neg,← mul_div_assoc,mul_one,← sub_eq_add_neg]
    exact sub_nonneg.mpr (he ht.2)
  have hh := hc (left_mem_Icc.mpr hs) (right_mem_Icc.mpr hs) hs
  simp only [sub_sub_cancel] at hh
  linarith

lemma choose_cut (hL : 0 < L) (hd : 0 < d) (C : ℝ) :
    ∃ η > 0, η < L ∧ C < d*(Real.log L-Real.log η) := by
  let u := min (Real.log L-1) (Real.log L-C/d-1)
  have hu : u < Real.log L := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hv : u < Real.log L-C/d := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  refine ⟨Real.exp u,Real.exp_pos _,(Real.exp_lt_exp.mpr hu).trans_eq (Real.exp_log hL),?_⟩
  rw [Real.log_exp,mul_comm,← div_lt_iff₀ hd]
  linarith

lemma Climb.exclude {f : ℝ → ℝ} (h : Climb f s y η (d*m)) (hη : 0 < η)
    (hL : 0 < L) (h₁ : η < L) (h₂ : L ≤ y-s) (hd : 0 < d) (hm : 0 < m)
    (hC : C < d*(Real.log L-Real.log η)) (hf : |f s| ≤ C*m) (hz : f y = 0) : False := by
  have hl := h.lower hη (by linarith)
  rw [hz,zero_sub] at hl
  have hb := (hl.trans (neg_le_abs _)).trans hf
  have ht := Real.log_le_log hL h₂
  have hu := hC.trans_le (mul_le_mul_of_nonneg_left
    (sub_le_sub ht le_rfl) hd.le)
  exact (mul_lt_mul_of_pos_right hu hm).not_ge (by convert hb using 1;ring)

lemma climb_rate {l r t v : ℝ} (hl : 0 < l) (hr : 0 < r) (hm : 0 < m) (hd : 0 < d)
    (ht : t ≤ y) (hη : 0 < η) (hc : 0 < C)
    (hv : d*m*(y-t) ≤ v*(l*r))
    (h : t ≤ y-η → l ≤ C*(y-t) ∧ r ≤ C*(y-t)) :
    0 ≤ v ∧ (t ≤ y-η → (d/C^2*m)/(y-t) ≤ v) := by
  have hp := mul_pos hl hr
  have hn := nonneg_of_mul_nonneg_left
    ((mul_nonneg (mul_pos hd hm).le (sub_nonneg.mpr ht)).trans hv) hp
  refine ⟨hn,fun he => ?_⟩
  have h₁ : 0 < y-t := by linarith
  obtain ⟨h₂,h₃⟩ := h he
  have ha := hv.trans (mul_le_mul_of_nonneg_left (mul_le_mul h₂ h₃ hr.le (hl.le.trans h₂)) hn)
  field_simp
  apply le_of_mul_le_mul_right _ h₁
  linarith

end CrossZero.UpperArc.Twin
