module

public import CrossZero.SaddleCutoff

@[expose] public section

/-! The test function absorbs both end layers. A lower bound for
the width is needed only on a fixed interval in the open half-line. -/
noncomputable section
open Set Filter Topology Real
namespace CrossZero.Power.Upper

variable {S : Data} {M r η L t : ℝ}

lemma cut_tilt_low (h : Saddle S M) (hr : 0 < r) (ht : r ≤ 1/2) (hc : 1/2 ≤ cut η r) :
    1/8 ≤ (1/4 - 3*side S r*cut η r)*tilt S r := by
  have hf : 1/2 ≤ side S r := by
    have he : r/S.U ≤ 1/2 := (div_le_iff₀ h.pos).mpr (by linarith [h.low,h.high])
    unfold side
    linarith
  have ha : 1/4 - 3*side S r*cut η r ≤ -(1/2) := by nlinarith
  have hb : tilt S r ≤ -(1/2) := by
    have hh := div_le_self hr.le h.central_pos
    unfold tilt
    linarith
  nlinarith [mul_le_mul_of_nonpos_right ha (show tilt S r ≤ 0 by linarith)]

lemma cut_tilt_high (h : Saddle S M) (hη : 0 < η) (hr : 4 ≤ r) :
    1/8 ≤ (1/4 - 3*side S r*cut η r)*tilt S r := by
  have ht : 1 ≤ tilt S r := by
    have hh : 2 ≤ r/central S := (le_div_iff₀ h.center_inside.1).mpr (by linarith [h.central_lt])
    unfold tilt
    linarith
  have he := cut_tilt_large h hη (show central S ≤ r by linarith [h.central_lt])
  nlinarith

def Wide (S : Data) (L t : ℝ) := ∀ r ∈ Icc t 4, 2*L ≤ radicand S r

lemma cost_bound (h : Saddle S M) (hl : 0 < L) (hη : 0 < η) (hd : S.d ≤ η) (he : L*η ≤ 1/8)
    (ht : t < 1/2) (hc : ∀ r ∈ Ioc 0 t, 1/2 ≤ cut η r) (hw : Wide S L t)
    (hr : 0 < r) (hu : r < S.U) (hz : 0 ≤ radicand S r) :
    L/8 ≤ cost S L η r := by
  refine le_trans ?_ (cost_lower h hl hη hd he hr hu hz)
  rw [mul_assoc L]
  rcases le_total r t with hr'|hr'
  · have he' := cut_tilt_low h hr (hr'.trans ht.le) (hc r ⟨hr,hr'⟩)
    linarith [mul_le_mul_of_nonneg_left he' hl.le]
  rcases le_total 4 r with hh|hh
  · linarith [mul_le_mul_of_nonneg_left (cut_tilt_high h hη hh) hl.le]
  linarith [mul_le_mul_of_nonneg_left (cut_tilt_mid h hη hr hu) hl.le,hw _ ⟨hr',hh⟩]

def factor (S : Data) (L : ℝ) := gain S (central S) + defect S*L/4
def correction (S : Data) (L η r : ℝ) := arm S r + defect S*L*weighted S η r
def slope (S : Data) (L η r : ℝ) :=
  (gain S (central S) - gain S r) * tilt S r + defect S*cost S L η r - factor S L*tilt S r

lemma factor_mem (h : Saddle S M) (hd : 0 < defect S) (hl : 0 < L)
    (hu : defect S*L ≤ 1) : factor S L ∈ Ioc 0 4 := by
  obtain ⟨ha,hb⟩ := gain_at_center h hd
  unfold factor
  exact ⟨by linarith [mul_pos hd hl],by linarith⟩

lemma correction_deriv (h : Saddle S M) (hr : 0 < r) (hu : r < S.U) (L η : ℝ) :
    HasDerivAt (correction S L η) (rho S r * slope S L η r) r := by
  refine ((arm_deriv h hr hu).add ((weighted_deriv h hr η).const_mul (defect S*L))).congr_deriv ?_
  rw [force_tilt h]
  unfold slope cost factor
  ring

lemma correction_cont (h : Saddle S M) (hd : 0 < defect S) (L η : ℝ) :
    ContinuousOn (correction S L η) (Icc S.l S.U) :=
  (arm_cont h hd).add (continuousOn_const.mul (fun _ hr =>
    (weighted_deriv h (h.basic.lp.trans_le hr.1) η).continuousAt.continuousWithinAt))

lemma correction_zero (hr : 0 < r) (hv : V S S.U ≤ V S r) (L η : ℝ) :
    correction S L η r = 0 := by
  simp [correction,arm,weighted,body_zero hr hv]

lemma slope_bound (h : Saddle S M) (hd : 0 < defect S) (hl : 0 < L) (hη : 0 < η)
    (hd' : S.d ≤ η) (he : L*η ≤ 1/8) (ht : t < 1/2)
    (hc : ∀ r ∈ Ioc 0 t, 1/2 ≤ cut η r) (hw : Wide S L t)
    (hr : 0 < r) (hu : r < S.U) (hz : 0 ≤ radicand S r) :
    defect S * (L/8) ≤ slope S L η r + factor S L*tilt S r := by
  have hh := cost_bound h hl hη hd' he ht hc hw hr hu hz
  unfold slope
  linarith [tilt_gain h hd hr hu,mul_le_mul_of_nonneg_left hh hd.le]

end CrossZero.Power.Upper
