module

public import CrossZero.NegativeBounds

@[expose] public section

/-! The inverse moment becomes arbitrarily large near the zero level,
whereas at any fixed earlier height its ratio to the mass is bounded. -/
noncomputable section
open Set Filter Topology Real MeasureTheory
namespace CrossZero.Power.Negative

variable {d l Q m u r : ℝ}

lemma inverse_upper (h : small d) (hb : Band (data d l) Q)
    (hm : m ∈ Ioo (0:ℝ) (1/2)) (he : pot d Q < pot d m) :
    inverse (data d l) Q ≤ (1/m)*mass (data d l) Q := by
  refine moment_upper hb.basic.lp (band_le h hb) inv_cont ?_
  intro r hr hv
  have hp := hb.basic.lp.trans_le hr.1
  apply one_div_le_one_div_of_le hm.1
  by_contra! hn
  have ht := below_antitone hb.basic ⟨hp,(hn.trans hm.2).le⟩ ⟨hm.1,hm.2.le⟩ hn
  exact (show V (data d l) Q < V (data d l) m from he).not_ge (ht.trans hv).le

lemma width_low (h : small d) (hu : u ∈ Ioo (0:ℝ) (1/2)) (he : -(u^d) < pot d Q)
    (hr : r ∈ Icc u (2*u)) (l : ℝ) :
    1 ≤ width (data d l) (pot d Q) r := by
  have hp := hu.1.trans_le hr.1
  have hu' := Real.rpow_le_rpow hu.1.le hr.1 h.1.le
  have hg : -1 < pot d Q/r^d := (lt_div_iff₀ (Real.rpow_pos_of_pos hp d)).mpr (by linarith)
  have h₁ : 32 ≤ 1/d := (le_div_iff₀ h.1).mpr (by linarith [h.2])
  have h₂ : r/(1+d) ≤ 1 := (div_le_iff₀ (by linarith [h.1] : 0 < 1+d)).mpr
    (by linarith [hu.2,hr.2,h.1])
  rw [width_eq h hp,neg_div]
  exact (Real.le_sqrt zero_le_one (by linarith)).mpr (by linarith)

lemma inverse_lower (h : small d) (hu : u ∈ Ioo (0:ℝ) (1/2)) (he : -(u^d) < pot d Q)
    (hl : 0 < l) (hle : l ≤ u) :
    u^d/(4*u) ≤ inverse (data d l) Q := by
  have hp := hu.1
  rw [show u^d/(4*u) = (2*u-u)*(u^d/(2*u)^2) by field_simp; ring]
  refine moment_lower_on (S := data d l) hl hle (by linarith)
    (show 2*u ≤ top d by linarith [hu.2,top_large h]) inv_cont
    (fun r hr => by positivity) ?_
  intro r hr
  have hp' := hp.trans_le hr.1
  have hu' := Real.rpow_le_rpow hp.le hr.1 h.1.le
  have hw := width_low h hu he hr l
  rw [density]
  change _ ≤ r^d * (1/r) * width (data d l) (pot d Q) r/r
  calc
    _ ≤ r^d/r^2 := div_le_div₀ (by positivity) hu'
      (sq_pos_of_pos hp') (pow_le_pow_left₀ hp'.le hr.2 2)
    _ = r^d * (1/r) * 1/r := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hw (by positivity)) hp'.le

lemma choose_low (h : small d) (C : ℝ) :
    ∃ u ∈ Ioo (0:ℝ) (1/2), C < u^d/(4*u) := by
  have ha : 0 < 1-d := by linarith [h.2]
  have ht : Tendsto (fun u : ℝ => 4*C*u^(1-d)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Pi.mul_apply,Real.zero_rpow ha.ne',mul_zero] using!
      ((continuous_const (y := 4*C)).mul (Real.continuous_rpow_const ha.le)).continuousWithinAt
        (x := 0) (s := Ioi 0) |>.tendsto
  obtain ⟨u,hu,hc⟩ := ((eventually_mem_set.mpr
    (Ioo_mem_nhdsGT (show (0:ℝ) < 1/2 by norm_num))).and
    (ht.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)))).exists
  change 4*C*u^(1-d) < 1 at hc
  rw [Real.rpow_sub hu.1,Real.rpow_one,← mul_div_assoc,div_lt_iff₀
    (Real.rpow_pos_of_pos hu.1 _)] at hc
  exact ⟨u,hu,(lt_div_iff₀ (mul_pos (by norm_num) hu.1)).mpr (by linarith)⟩

theorem inverse_large (h : small d) (C : ℝ) :
    ∀ᶠ Q in 𝓝[<] (top d), ∀ᶠ l in 𝓝[>] (0:ℝ), C < inverse (data d l) Q := by
  obtain ⟨u,hu,hc⟩ := choose_low h C
  filter_upwards [(pot_last h).eventually
    (lt_mem_nhds (neg_neg_of_pos (Real.rpow_pos_of_pos hu.1 d)))] with Q he
  filter_upwards [Ioo_mem_nhdsGT hu.1] with l hl
  exact hc.trans_le (inverse_lower h hu he hl.1 hl.2.le)

end CrossZero.Power.Negative
