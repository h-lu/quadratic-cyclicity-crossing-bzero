module

public import CrossZero.CornerEdgeSign

@[expose] public section

/-! Both signs of the moving root, with continuous upper bounds
after extracting the signed width. -/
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

def leftLimit (q : Signal) := |h.scale₀ q.2*h.edgeDelta q.2|
def rightLimit (q : Signal) := -K₀ q.2 * (-(h.rateη (zoom (viewZ c q))*h.P (viewZ c q))) *
  coeffR h.edgeDelta q

lemma leftLimit_c (G A : ℝ) : ContinuousAt h.leftLimit (ref G A) :=
  by
    have hh : ContinuousAt (fun y => |h.scale₀ y*h.edgeDelta y|) (seed G A) :=
      ((h.scale₀_c G A).continuousAt.mul (h.edge_affine.1 G A).continuousAt).abs
    exact hh.comp (x := ref G A) (f := @Prod.snd Mix Data) continuousAt_snd
lemma rightLimit_c (G A : ℝ) : ContinuousAt h.rightLimit (ref G A) := by
  have hp : ContDiffAt ℝ 7 h.P (pole G A) := h.P_c rfl rfl rfl
  have hk : ContinuousAt (fun q : Signal => K₀ q.2) (ref G A) :=
    (K₀_c (n := 1)).continuous.continuousAt.comp (f := Prod.snd) continuousAt_snd
  exact (hk.neg.mul (((pullF h.rateη_c c G A).continuousAt.mul
    (pullZ hp c).continuousAt).neg)).mul (h.edge_affine.factor_c G A).1.continuousAt

lemma bound_le (G A : ℝ) : ∀ᶠ q in 𝓝 (ref G A), h.allowed (viewZ c q) → q.2.1.1.2 ≤ 0 →
    0 ≤ K₀ q.2 → h.edgeValue (viewZ c q) ≤ h.width (viewZ c q)*h.leftLimit q := by
  have ht : Tendsto (@Prod.snd Mix Data) (𝓝 (ref G A)) (𝓝 (seed G A)) :=
    continuousAt_snd.tendsto
  filter_upwards [ht.eventually (h.delta_formula G A),ht.eventually (h.signed G A),
    h.unit_sign G A] with q he hh hp hv hg hk
  have hτ : h.edgeTime (viewZ c q) ≤ 0 :=
    le_of_not_gt (fun hu => (neg_nonpos.mpr hk).not_gt (hh.2.trans_gt (mul_pos hu hh.1)))
  have hw : |h.edgeTime (viewZ c q)| ≤ h.width (viewZ c q) := by
    rw [abs_of_nonpos hτ,width]
    have h₀ : 0 < (viewZ c q).2.2 := h.live_pos (x := zoom (viewZ c q)) hv.2
    linarith
  calc
    _ ≤ -K₀ q.2*h.edgeDelta q.2 := by
      rw [viewZ,he];exact add_le_of_nonpos_left (mul_nonpos_of_nonpos_of_nonneg hg hp.1.le)
    _ = h.edgeTime (viewZ c q) * (h.scale₀ q.2*h.edgeDelta q.2) := by rw [hh.2,mul_assoc];rfl
    _ ≤ _ := (le_abs_self _).trans (by
      rw [abs_mul];exact mul_le_mul_of_nonneg_right hw (abs_nonneg _))

lemma bound_gt (G A : ℝ) : ∀ᶠ q in 𝓝 (ref G A), h.Solves q.2 q.1 → h.valid (viewZ c q) →
    q.2.1.1.2 ≤ 0 → K₀ q.2 < 0 →
    h.edgeValue (viewZ c q) ≤ h.width (viewZ c q)*h.rightLimit q := by
  filter_upwards [h.edge_expansion G A,h.unit_sign G A,h.η_eq G A,
    (viewZ_t c G A).eventually (h.key (p := Center.profile 1 0 G A) rfl rfl rfl)]
    with q he hs hh hx hm hv hg hk
  have hr := (hx hv).2.2.2.2
  rw [h.separate,hh] at hr
  have hρ : -(h.width (viewZ c q)*h.rateη (zoom (viewZ c q))*h.P (viewZ c q)) ≤ h.R₀ q.2 :=
    (neg_lt_iff_pos_add.mpr hr).le
  calc
    _ ≤ -K₀ q.2*h.R₀ q.2*coeffR h.edgeDelta q := by
      rw [he hm hv.1.1 hk];exact add_le_of_nonpos_left (mul_nonpos_of_nonpos_of_nonneg hg hs.2.1.le)
    _ ≤ _ := (mul_le_mul_of_nonpos_right (mul_le_mul_of_nonneg_left hρ (neg_pos.mpr hk).le)
      hs.2.2.le).trans (by unfold rightLimit;exact le_of_eq (by ring))

end Pair
end CrossZero.UpperArc.Corner
