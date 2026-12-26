module

public import CrossZero.CornerWidth

@[expose] public section

/-! A uniform lower bound for the comparison functions wherever
the left polynomial has a continuous upper bound after division. -/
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

lemma loss_c (G A : ℝ) : ContinuousAt (fun q => h.loss (viewZ c q)) (ref G A) :=
  (pullZ (G := G) (A := A) (n := 1) (scaleD_c c).contDiffAt c).continuousAt.mul
    (pullF h.E_c c G A).continuousAt

lemma factors (G A : ℝ) : ∀ᶠ q in 𝓝 (ref G A),
    0 < h.A (viewZ c q) ∧ 0 < h.V (zoom (viewZ c q)) ∧ 0 ≤ h.loss (viewZ c q) := by
  have ht := view_t c G A
  have hu := h.launch_t.comp ht
  have he := h.E0.trans_gt one_pos
  have hv := h.V0.trans_gt one_pos
  filter_upwards [hu.eventually (h.U_c.continuousAt.eventually (lt_mem_nhds h.U0)),
    ht.eventually (h.V_c.continuousAt.eventually (lt_mem_nhds hv)),
    ht.eventually (h.E_c.continuousAt.eventually (lt_mem_nhds he))] with q hu hv he
  exact ⟨hu,hv,mul_nonneg (sq_nonneg _) he.le⟩

lemma weighted_pos {X L U V B D : ℝ} (hx : 0 < X) (hd : 0 ≤ D) (hu : B*D < U)
    (hv : B*D < V) (hl : L ≤ X*B) : 0 < X*U-L*D ∧ 0 < X*V-L*D := by
  have hh := mul_le_mul_of_nonneg_right hl hd
  rw [mul_assoc] at hh
  exact ⟨sub_pos.mpr (hh.trans_lt (mul_lt_mul_of_pos_left hu hx)),
    sub_pos.mpr (hh.trans_lt (mul_lt_mul_of_pos_left hv hx))⟩

lemma width_control {B : Signal → ℝ} (hc : ContinuousAt B (ref G₀ A₀)) :
    ∀ᶠ q in 𝓝 (ref G₀ A₀), h.allowed (viewZ c q) →
      h.pl (viewZ c q) ≤ h.width (viewZ c q)*B q → 0 < h.Z q ∧ 0 < h.T q := by
  have ht : Tendsto (fun q => B q*h.loss (viewZ c q)) (𝓝 (ref G₀ A₀)) (𝓝 0) := by
    simpa only [Pi.mul_apply,viewZ_ref,h.loss0,mul_zero] using! (hc.mul (h.loss_c G₀ A₀)).tendsto
  have hz := (h.unitZ_c G₀ A₀).tendsto
  have hu := (h.unitT_c G₀ A₀).tendsto
  rw [h.unitZ0] at hz
  rw [h.unitT0] at hu
  filter_upwards [h.factors G₀ A₀,h.weighted G₀ A₀,
    ht.eventually_lt hz one_pos,ht.eventually_lt hu one_pos] with q hh he hz ht hp hl
  rw [he.1,he.2]
  exact weighted_pos (h.width_pos hp) hh.2.2 hz ht hl

end Pair
end CrossZero.UpperArc.Corner
