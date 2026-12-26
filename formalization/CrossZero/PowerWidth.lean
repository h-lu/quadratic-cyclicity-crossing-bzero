module

public import CrossZero.PowerEnergy

@[expose] public section

/-! Horizontal half-width of the power-law level in the original
coordinates, extended by zero outside the allowed heights. -/
noncomputable section
open Set Filter Topology Real
namespace CrossZero.Power

def width (S : Data) (e r : ℝ) := √(2*(e-V S r)/W S r)
def level (S : Data) (Q : ℝ) : Orbit :=
  (q ⁻¹' Icc S.l S.U) ∩ E S ⁻¹' {V S Q}

variable {S : Data} {r Q e : ℝ} {z : Plane}
lemma width_nonneg (S : Data) (e r : ℝ) : 0 ≤ width S e r := sqrt_nonneg _

lemma width_zero (hr : 0 < r) (h : e ≤ V S r) : width S e r = 0 :=
  sqrt_eq_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (W_pos S hr).le)

lemma width_pos (hr : 0 < r) : 0 < width S e r ↔ V S r < e := by
  rw [width,sqrt_pos,div_pos_iff_of_pos_right (W_pos S hr)]
  constructor <;> intro <;> linarith

lemma width_mono (S : Data) (hr : 0 < r) : Monotone (fun e => width S e r) :=
  fun a b hab => Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith) (W_pos S hr).le)

lemma width_continuous (hr : 0 < r) (S : Data) (e : ℝ) : ContinuousAt (width S e) r :=
  ((continuousAt_const.mul (continuousAt_const.sub (V_cont S hr))).div
    (W_deriv S hr).continuousAt (W_pos S hr).ne').sqrt

lemma width_sq (hr : 0 < r) (h : V S r ≤ e) :
    width S e r ^ 2 = 2*(e-V S r)/W S r :=
  Real.sq_sqrt (div_nonneg (by linarith) (W_pos S hr).le)

lemma level_pos (h : Basic S) (hz : z ∈ level S Q) : 0 < q z := h.lp.trans_le hz.1.1

lemma level_width (h : Basic S) (hz : z ∈ level S Q) :
    width S (V S Q) (q z) = |z.1| := by
  have he : W S (q z) * (z.1^2/2) + V S (q z) = V S Q := hz.2
  rw [width,show 2 * (V S Q - V S (q z))/W S (q z) = z.1^2 by
    rw [div_eq_iff (W_pos S (level_pos h hz)).ne']; linarith,Real.sqrt_sq_eq_abs]

lemma level_strict (h : Band S Q) (hz : z ∈ level S Q) :
    q z ∈ Ioo S.l S.U := by
  have he : W S (q z) * (z.1^2/2) + V S (q z) = V S Q := hz.2
  have hv : V S (q z) ≤ V S Q := by
    linarith [mul_nonneg (W_pos S (level_pos h.basic hz)).le (div_nonneg (sq_nonneg z.1) (by norm_num : (0:ℝ) ≤ 2))]
  refine ⟨hz.1.1.lt_of_ne ?_,hz.1.2.lt_of_ne ?_⟩
  · intro e
    rw [← e] at hv
    exact h.floor.not_ge hv
  intro e
  rw [e] at hv
  exact (V_strictMono h.basic ⟨by linarith [h.large],h.upper.le⟩
    ⟨by linarith [h.large,h.upper],le_rfl⟩ h.upper).not_ge hv

lemma level_wide (h : Band S Q) (hz : z ∈ level S Q)
    (hl : 1/2 ≤ q z) (hh : q z ≤ 4) : 4 < |z.1| := by
  have he : W S (q z) * (z.1^2/2) + V S (q z) = V S Q := hz.2
  have hm := h.middle hl hh
  rw [← sq_lt_sq₀ (by norm_num : (0:ℝ) ≤ 4) (abs_nonneg z.1),sq_abs]
  by_contra! hn
  linarith [mul_le_mul_of_nonneg_left hn (W_pos S (level_pos h.basic hz)).le]

lemma level_compact (h : Band S Q) : IsCompact (level S Q) := by
  have hc : ContinuousOn (E S) (q ⁻¹' Icc S.l S.U) := by
    intro z hz
    have hq : 0 < q z := h.basic.lp.trans_le hz.1
    exact ((((W_deriv S hq).continuousAt.comp continuous_q.continuousAt).mul
      (show ContinuousAt (fun z : Plane => z.1^2/2) z by fun_prop)).add
      ((V_cont S hq).comp continuous_q.continuousAt)).continuousWithinAt
  have hw : ContinuousOn (width S (V S Q)) (Icc S.l S.U) :=
    fun r hr => (width_continuous (h.basic.lp.trans_le hr.1) S _).continuousWithinAt
  obtain ⟨M,hm⟩ := (isCompact_Icc.image_of_continuousOn hw).bddAbove
  have hk : IsCompact (Icc (-M) M ×ˢ Icc (S.l-1) (S.U-1)) := isCompact_Icc.prod isCompact_Icc
  refine hk.of_isClosed_subset (hc.preimage_isClosed_of_isClosed
    (isClosed_Icc.preimage continuous_q) isClosed_singleton) ?_
  intro z hz
  have hx : |z.1| ≤ M := by
    rw [← level_width h.basic hz]
    exact hm (mem_image_of_mem _ hz.1)
  obtain ⟨hl,hu⟩ := level_strict h hz
  unfold q at hl hu
  exact ⟨abs_le.mp hx,⟨by linarith,by linarith⟩⟩

end CrossZero.Power
