module

public import CrossZero.TriangleLog

@[expose] public section

/-! A polynomial lower estimate on the inverse moment at the third
test height. A short interval near the bottom is sufficient. -/
noncomputable section
open Set Filter Topology Real MeasureTheory
namespace CrossZero.Power.Upper.Triangle

variable {S : Data} {M Q r t L R K D : ℝ}

lemma low_power (h : Window S M) (ht : 0 < t) (ht' : t ≤ 1)
    (hr : t^4 ≤ r) : t ≤ W S r := by
  have hh : 4*S.d ≤ 1 := by linarith [h.small]
  have hp := Real.rpow_le_rpow_of_exponent_ge ht ht' hh
  rw [Real.rpow_one,show (4:ℝ)*S.d = ↑(4:ℕ)*S.d by norm_num,Real.rpow_natCast_mul ht.le] at hp
  exact hp.trans (Real.rpow_le_rpow (by positivity) hr h.pos.le)

lemma bottom_width (h : Window S M) (hq : 0 < Q) (hu : Q < S.U)
    (ht : 0 < t) (ht' : t ≤ 1) (hd : 16*S.U*t ≤ 1) (he : side S Q = t)
    (hg : gap S ≤ t^2) (hr : t^4 ≤ r) (hu' : r ≤ 1/2) :
    1/2 ≤ width S (V S Q) r := by
  have hp := h.saddle.pos
  have ha : r ≤ S.U/2 := by linarith [h.large]
  have hh := side_half h ha
  have hw := low_power h ht ht' hr
  have hb : 1/4 ≤ side S r^2 := by nlinarith
  refine hh.trans (width_lower h hq hu.le (lt_of_lt_of_le (by positivity) hr)
    (ha.trans (half_lt_self hp).le) ?_)
  rw [he]
  refine le_trans ?_ (mul_le_mul hw hb (by norm_num) (ht.le.trans hw))
  nlinarith [mul_le_mul_of_nonneg_right hd ht.le,mul_le_mul_of_nonneg_left hg hp.le]

lemma floor_below (h : Window S M) (hl : M ≤ Q) (hu : Q ≤ S.U)
    (hr : 0 < r) (hu' : r ≤ 1/2) (hw : 0 < width S (V S Q) r) : S.l < r := by
  have hv := (width_pos hr).mp hw
  have he := (h.saddle.energy (by linarith [h.saddle.low] : 2 ≤ Q) hu).trans_lt h.saddle.floor
  by_contra! hn
  exact (hv.trans he).not_ge
    ((below_antitone h.saddle.basic).antitoneOn ⟨hr,hu'⟩
      ⟨h.saddle.basic.lp,h.saddle.basic.lt.le⟩ hn)

theorem inverse_bound (h : Window S M) (hl : M ≤ Q) (hu : Q < S.U)
    (ht : 0 < t) (ht' : t ≤ 1) (hc : 2*t^4 ≤ 1/2)
    (hd : 16*S.U*t ≤ 1) (he : side S Q = t) (hg : gap S ≤ t^2) :
    1/(8*t^3) ≤ inverse S Q := by
  have hq : 0 < Q := by linarith [h.saddle.low]
  have ha : 0 < t^4 := by positivity
  have hb : t^4 ≤ 2*t^4 := by linarith
  have hw {r : ℝ} := bottom_width (r := r) h hq hu ht ht' hd he hg
  have hp := floor_below h hl hu.le ha (hb.trans hc)
    (by linarith [hw le_rfl (hb.trans hc)] : 0 < width S (V S Q) (t^4))
  have hi (r) (hr : r ∈ Icc (t^4) (2*t^4)) :
      t/2/(2*t^4)^2 ≤ density S (V S Q) (fun r => 1/r) r := by
    have hr' := ha.trans_le hr.1
    have h₁ := hw hr.1 (hr.2.trans hc)
    have h₂ := low_power h ht ht' hr.1
    have hm : t/2 ≤ W S r * width S (V S Q) r := by
      nlinarith [mul_le_mul h₂ h₁ (by norm_num) (W_pos S hr').le]
    have hn := (sq_le_sq₀ hr'.le (hr'.le.trans hr.2)).mpr hr.2
    rw [density,show W S r * (1/r) * width S (V S Q) r / r =
      W S r * width S (V S Q) r / r^2 by field_simp]
    exact div_le_div₀ ((half_pos ht).le.trans hm) hm (sq_pos_of_pos hr') hn
  refine le_trans ?_ (moment_lower_on h.saddle.basic.lp hp.le hb (by linarith [h.large] : 2*t^4 ≤ S.U)
    inv_cont (fun r hr => (one_div_pos.mpr hr).le) hi)
  apply le_of_eq
  field_simp
  ring

end CrossZero.Power.Upper.Triangle
