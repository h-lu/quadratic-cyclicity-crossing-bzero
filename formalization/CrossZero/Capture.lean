module

public import CrossZero.Strip

@[expose] public section

/-! The tube-to-height implication in Lemma 5, quantitatively.
In particular the tube hypothesis is one-sided containment. -/

noncomputable section
open Set Metric Filter Topology
namespace CrossZero

def captureRadius (M : ℝ) := min (1/32) (1/(3+M))

lemma captureRadius_pos {M : ℝ} (hM : 0 ≤ M) : 0 < captureRadius M := by
  unfold captureRadius
  positivity

lemma coord_le_dist (u w : PoincareDisc) (i : Fin 3) :
    |u.val i - w.val i| ≤ dist u w := by
  have h := PiLp.norm_apply_le (u.val - w.val) i
  rw [PiLp.sub_apply,Real.norm_eq_abs] at h
  exact h.trans (PoincareDisc.norm_sub_le_dist u w)

lemma norm_lift_le {z : Plane} (hx : |z.1| ≤ 1) :
    Real.sqrt (1 + z.1^2 + z.2^2) ≤ 3 + |q z| := by
  have hx2 : z.1^2 ≤ 1 := by
    have h := (sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr hx
    simpa using h
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have h1 : -q z ≤ |q z| := neg_le_abs _
  have h2 := sq_abs (q z)
  have h3 := abs_nonneg (q z)
  unfold q at *
  nlinarith

/-- A bounded-x point with |q|>1/4 inside the indicated tube is high
on the positive side. The estimate covers the entire negative half-plane. -/
theorem tube_point_high {M : ℝ} (hM : 0 ≤ M) {z : Plane}
    (hx : |z.1| ≤ 1) (hq : 1/4 < |q z|) (ht : poincareEmbed z ∈ tube H (captureRadius M)) :
    M < q z := by
  let r := Real.sqrt (1 + z.1^2 + z.2^2)
  have hr : 0 < r := by unfold r; positivity
  have hrl : r ≤ 3 + |q z| := norm_lift_le hx
  have hbig : 1/13 < |q z / r| := by
    rw [abs_div,abs_of_pos hr,lt_div_iff₀ hr]
    linarith
  obtain ⟨w,hw,hnear⟩ := (infDist_lt_iff nonempty_hemicycle).mp ht
  have hn : dist (poincareEmbed z) w < 1/32 := hnear.trans_le
    (min_le_left (1/32 : ℝ) (1/(3+M)))
  have hnm : dist (poincareEmbed z) w < 1/(3+M) := hnear.trans_le
    (min_le_right (1/32 : ℝ) (1/(3+M)))
  have hy : |z.2 / r - w.val 1| < 1/32 :=
    (coord_le_dist (poincareEmbed z) w 1).trans_lt hn
  have hz : |1 / r - w.val 2| < 1/32 :=
    (coord_le_dist (poincareEmbed z) w 2).trans_lt hn
  have he : q z / r = z.2 / r + 1 / r := by unfold q; ring
  rw [hemicycle_eq_closed] at hw
  rcases hw with ⟨hew,hwy⟩ | hsum
  · have hqpos : 0 ≤ q z := by
      by_contra! hqneg
      rw [abs_of_neg (div_neg_of_neg_of_pos hqneg hr)] at hbig
      linarith [(abs_lt.mp hy).1,one_div_pos.mpr hr]
    have hc : |1 / r - w.val 2| < 1 / (3+M) :=
      (coord_le_dist (poincareEmbed z) w 2).trans_lt hnm
    rw [hew, sub_zero, abs_of_pos (one_div_pos.mpr hr)] at hc
    have hlt := (one_div_lt_one_div hr (by linarith : 0 < 3+M)).mp hc
    rw [abs_of_nonneg hqpos] at hrl
    linarith
  · have hsmall : |q z / r| < 1/13 := by
      rw [he,abs_lt]
      obtain ⟨h₁,h₂⟩ := abs_lt.mp hy
      obtain ⟨h₃,h₄⟩ := abs_lt.mp hz
      constructor <;> linarith
    exact (hbig.not_ge hsmall.le).elim

variable {B k α b δ : ℝ} {Γ : Orbit}

/-- The first assertion of Lemma 5 with explicit constants. The upper
turn is on the original orbit and is a regular horizontal crossing. -/
theorem capture {M : ℝ} (hM : 0 ≤ M) (hs : small B k α b δ)
    (hΓ : IsPeriodicOrbit (Y B k α b δ) Γ) (ht : InTube H (captureRadius M) Γ) :
    (∀ z ∈ Γ, 0 < q z) ∧
      ∃ Q > M, upperTurn δ Q ∈ Γ ∧ (∀ z ∈ Γ, q z ≤ Q) ∧
      ((Y B k α b δ).eval (upperTurn δ Q)).1 < 0 := by
  obtain ⟨z,hz,hm,hq,hx⟩ := high_abs_turn hs hΓ
  have hhigh := tube_point_high hM hx hq (ht (mem_image_of_mem _ hz))
  have hp := hM.trans_lt hhigh
  have hpos := (q_sign hΓ).resolve_right fun hn => (hn z hz).not_ge hp.le
  have hmax : IsMaxOn q Γ z := by
    intro w hw
    simpa [abs_of_pos (hpos w hw),abs_of_pos hp] using hm w hw
  have he := eq_upperTurn hΓ hz hmax
  refine ⟨hpos,q z,hhigh,?_,fun w hw => hmax hw,?_⟩
  · rwa [← he]
  · rw [← he]
    exact (regular_abs_turn hΓ hz hm).2

/-- A non-parametric section with a genuine first return about the captured
orbit. Its coordinate is height displacement on the line through the turn. -/
theorem capture_return {M : ℝ} (hM : 0 ≤ M) (hs : small B k α b δ)
    (hΓ : IsPeriodicOrbit (Y B k α b δ) Γ) (ht : InTube H (captureRadius M) Γ) :
    ∃ Q > M, (∀ z ∈ Γ, q z ≤ Q) ∧ ∃ T P τ ε,
      IsFirstReturnMap (Y B k α b δ) Γ (upperTurn δ Q) (0,1) T P τ ε ∧
      limitCycleMultiplicity (Y B k α b δ) Γ = returnMultiplicity P := by
  obtain ⟨_,Q,hQ,hz,hm,hneg⟩ := capture hM hs hΓ ht
  obtain ⟨γ,T,hi,hp⟩ := exists_isMinimalPeriodParam hΓ _ hz
  have htr : det2 ((Y B k α b δ).eval (upperTurn δ Q)) (0,1) ≠ 0 := by
    rw [det2_apply]
    simpa only [mul_one, mul_zero,sub_zero] using hneg.ne
  obtain ⟨P,τ,ε,hret⟩ := exists_isFirstReturnMap hi hp htr
  exact ⟨Q,hQ,hm,T,P,τ,ε,hret,limitCycleMultiplicity_eq_returnMultiplicity hret⟩

end CrossZero
