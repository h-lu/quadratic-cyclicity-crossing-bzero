module

public import CrossZero.TriangleInverse

@[expose] public section

/-! All four first-variation signs use a common intercept and a
single positive drift. -/
noncomputable section
open Set Filter Topology Real MeasureTheory
namespace CrossZero.Power.Upper.Triangle

variable {S : Data} {M Q r t L R K D : ℝ}

def intercept (S : Data) (K : ℝ) := -(central S + gap S*K)

lemma initial_neg (h : Window S M) (hk : S.U / side S M ^ 2 < K) :
    A S 1 (intercept S K) 0 M < 0 := by
  have hm : 0 < mass S M := moment_pos h.saddle le_rfl h.saddle.high.le
    continuousOn_const (fun _ _ => one_pos)
  have he := (reduced_upper h le_rfl h.saddle.high).trans_lt (mul_lt_mul_of_pos_right hk hm)
  have ha := formula h le_rfl h.saddle.high.le K 0
  rw [mul_zero,zero_mul,sub_zero] at ha
  rw [intercept,ha]
  exact mul_neg_of_pos_of_neg h.above (sub_neg.mpr he)

def gain_test (U t K : ℝ) :=
  (K+9) * (2*U^3) < (1/64)*(log (U-U/2)-log (U-t))

lemma mid_rise (h : Window S M) (hk : 0 < K) (hq : 0 < Q) (hu : Q ≤ S.U)
    (ht : S.U/2 < t) (ht' : t < S.U) (ha : gain_test S.U t K)
    (he : 2*S.U*(side S Q^2 + gap S) ≤ side S t^2) :
    (K+1)*mass S Q < reduced S Q := by
  have hh := ha.trans_le (log_bound h hq hu ht ht' he)
  linarith [mul_le_mul_of_nonneg_left (mass_bound h hq hu) (by positivity : 0 ≤ K+9)]

lemma upper_pair (h : Window S M) (hk : 0 < K) (hl : M < L) (hu : L < S.U)
    (ht : S.U/2 < t) (ht' : t < S.U) (ha : gain_test S.U t K)
    (he : 2*S.U*(side S L^2 + gap S) ≤ side S t^2) :
    0 < A S 1 (intercept S K) (gap S * allowance S.U L) L ∧
      0 < A S 1 (intercept S K) 0 S.U := by
  have hp : 0 < L := by linarith [h.saddle.low]
  have hi := inverse_cost h hl.le hu
  have hj := mid_rise h hk hp hu.le ht ht' ha he
  have he' : 2*S.U*(side S S.U^2 + gap S) ≤ side S t^2 := by
    rw [side_saddle h.saddle]
    nlinarith [mul_nonneg h.saddle.pos.le (sq_nonneg (side S L))]
  have hj' := mid_rise h hk h.saddle.pos le_rfl ht ht' ha he'
  have hz := formula h h.saddle.high.le le_rfl K 0
  rw [mul_zero,zero_mul,sub_zero] at hz
  rw [intercept,formula h hl.le hu.le,hz]
  constructor
  · exact mul_pos h.above (by linarith)
  exact mul_pos h.above (by linarith [mass_nn h S.U])

lemma compare_terms {U d x y z : ℝ} (hp : 0 < U) (ht : 0 < t) (hd : d ≤ 1/4)
    (hD : 32*U^4*t < D) (hK : 0 < K)
    (hx : x ≤ (U/t^2)*y) (hy : 0 ≤ y) (hy' : y ≤ 2*U^3) (hz : 1/(8*t^3) ≤ z) :
    x - K*y - D*((1-d)*z) < 0 := by
  have hh := hx.trans (mul_le_mul_of_nonneg_left hy' (by positivity : 0 ≤ U/t^2))
  have ha : (U/t^2)*(2*U^3) < D * (1/2*(1/(8*t^3))) := by
    field_simp
    linarith
  have hD' : 0 < D := lt_trans (by positivity) hD
  have hb := mul_le_mul_of_nonneg_left
    (mul_le_mul (show 1/2 ≤ 1-d by linarith) hz (by positivity) (by linarith)) hD'.le
  linarith [mul_nonneg hK.le hy]

lemma late_neg (h : Window S M) (hl : M ≤ Q) (hu : Q < S.U)
    (ht : 0 < t) (ht' : t ≤ 1) (hc : 2*t^4 ≤ 1/2)
    (hd : 16*S.U*t ≤ 1) (he : side S Q = t) (hg : gap S ≤ t^2)
    (hD : 32*S.U^4*t < D) (hK : 0 < K) :
    A S 1 (intercept S K) (gap S*D) Q < 0 := by
  rw [intercept,formula h hl hu.le]
  have hh := reduced_upper h hl hu
  rw [he] at hh
  exact mul_neg_of_pos_of_neg h.above
    (compare_terms h.saddle.pos ht h.small hD hK hh (mass_nn h Q)
      (mass_bound h (by linarith [h.saddle.low] : 0 < Q) hu.le)
      (inverse_bound h hl hu ht ht' hc hd he hg))

end CrossZero.Power.Upper.Triangle
