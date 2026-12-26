module

public import CrossZero.CornerLoss

@[expose] public section

/-! If the left factor is large, positivity follows directly from
the original numerator, without dividing by the comparison function. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Corner
open Horizontal Fiber Saddle
variable {c s t u v a w κ y : ℝ} {p : Settings} {x : Family} {z : Zoom}

variable {K : Set BasePoint} {N : ℕ} {b : Chart K (8+1)}
  {W : Weight b (N+1)} {M : ℝ}
open Peak (atTime)

open Center
open Peak (onAxis zoom_onAxis adjustTime)
open Pole (lin quad rest split_axes axisSlice)
namespace Pair
variable (h : Pair W c v) {G₀ A₀ : ℝ} {y : Data}
variable {q : Signal} {R : Signal → ℝ} {n : ℕ}

def threshold (z : Zoom) := h.P z*h.V (zoom z)/h.A z

lemma threshold_c (G A : ℝ) :
    ContinuousAt (fun q => h.threshold (viewZ c q)) (ref G A) := by
  have h₁ : ContDiffAt ℝ 7 h.P (pole G A) := h.P_c rfl rfl rfl
  have h₂ : ContDiffAt ℝ 9 h.A (pole G A) := h.A_c rfl rfl rfl
  exact ((pullZ h₁ c).continuousAt.mul (pullF h.V_c c G A).continuousAt).div
    (pullZ h₂ c).continuousAt (h.factors G A).self_of_nhds.1.ne'

lemma expansion (z : Zoom) :
    h.num z = -h.ρ z*(h.width z*h.V (zoom z)) +
      h.η z*(h.A z*h.pl z-h.P z*(h.width z*h.V (zoom z))) +
      h.pr z*h.pl z*h.loss z := by
  rw [h.decompose,H₁,h.separate,G,
    show h.lrate (zoom z) = h.width z*h.V (zoom z) from rfl,loss]
  ring

lemma large_left (hz : h.allowed z) (ha : 0 < h.A z) (hv : 0 < h.V (zoom z))
    (he : 0 < h.η z) (hd : 0 ≤ h.loss z) (hl : 0 < h.pl z) (hr : 0 < h.pr z)
    (hp : h.ρ z ≤ 0) (hx : h.width z*h.threshold z < h.pl z) : 0 < h.num z := by
  have hs : h.P z*(h.width z*h.V (zoom z)) < h.A z*h.pl z := by
    rw [threshold,← mul_div_assoc,div_lt_iff₀' ha] at hx
    rwa [mul_left_comm] at hx
  rw [h.expansion]
  exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos
    (mul_nonneg (neg_nonneg.mpr hp) (mul_pos (h.width_pos hz) hv).le)
    (mul_pos he (sub_pos.mpr hs))) (mul_nonneg (mul_pos hr hl).le hd)

lemma sign_pos {a b x : ℝ} (hx : 0 < x) (ha : 0 ≤ a) (hb : b ≤ 0)
    (h : b ≠ 0 ∨ a ≠ 0) : 0 < a-b*x := by
  rcases h with h|h
  · exact sub_pos.mpr ((mul_neg_of_neg_of_pos (hb.lt_of_ne h) hx).trans_le ha)
  exact sub_pos.mpr ((mul_nonpos_of_nonpos_of_nonneg hb hx.le).trans_lt (ha.lt_of_ne h.symm))

lemma sign_neg {a b x : ℝ} (hx : 0 < x) (ha : a ≤ 0) (hb : 0 ≤ b)
    (h : b ≠ 0 ∨ a ≠ 0) : a-b*x < 0 := by
  rcases h with h|h
  · exact sub_neg.mpr (ha.trans_lt (mul_pos (hb.lt_of_ne h.symm) hx))
  exact sub_neg.mpr ((ha.lt_of_ne h).trans_le (mul_nonneg hb hx.le))

lemma nonneg_phase (G A : ℝ) : ∀ᶠ q in 𝓝 (ref G A), h.Solves q.2 q.1 → h.valid (viewZ c q) →
    0 ≤ q.2.1.1.2 → h.R₀ q.2 ≤ 0 → 0 < h.F₁ q := by
  have ht := view_t c G A
  filter_upwards [h.F₁_d G A,h.F₁_eq G A,h.factors G A,ht.eventually h.atten,
    (viewZ_t c G A).eventually (h.key (p := Center.profile 1 0 G A) rfl rfl rfl),
    h.width_control (h.threshold_c G A)] with q hd he hh ht hk hc hs hv ha hb
  have hu := (hd hv.1).1
  rcases le_or_gt (h.pl (viewZ c q)) (h.width (viewZ c q)*h.threshold (viewZ c q)) with hl|hl
  · exact sign_pos (div_pos (hc hv.1 hl).1 hu) ha hb hs.2.2
  obtain ⟨_,_,_,hp,hr⟩ := hk hv
  have hg := h.large_left hv.1 hh.1 hh.2.1 (ht hv.1.2.2).1 hh.2.2 hp hr hb hl
  rw [he hs hv.1] at hg
  exact (mul_pos_iff_of_pos_left hu).mp hg

end Pair
end CrossZero.UpperArc.Corner
