module

public import CrossZero.CornerSignal

@[expose] public section

/-! The two smooth comparison functions and the normal form of
the stationary numerator on valid turns. -/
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

def Z (q : Signal) := h.G (viewZ c q)-h.η (viewZ c q)*h.H₂ q
def correction (q : Signal) := slope h.Z q-h.Z q*(slope h.J q/h.J q)
def T (q : Signal) := h.Z q - h.m (zoom (viewZ c q))*h.correction q
def F₁ (q : Signal) := q.2.1.1.2-h.R₀ q.2*(h.Z q/(h.η (viewZ c q)*h.J q))

lemma pullZ {R : Zoom → ℝ} {G A : ℝ} (hr : ContDiffAt ℝ n R (pole G A)) (c : ℝ) :
    ContDiffAt ℝ n (fun q => R (viewZ c q)) (ref G A) := by
  rw [← viewZ_ref c] at hr
  exact hr.comp _ (f := viewZ c) (viewZ_c c G A n)
lemma pullF {R : Family → ℝ} (hr : ContDiffAt ℝ n R tip) (c G A : ℝ) :
    ContDiffAt ℝ n (fun q => R (zoom (viewZ c q))) (ref G A) :=
  pullZ (pull (p := Center.profile 1 0 G A) rfl rfl rfl hr) c

lemma Z_c (G A : ℝ) : ContDiffAt ℝ 5 h.Z (ref G A) := by
  have hg : ContDiffAt ℝ 8 h.G (pole G A) := h.G_c rfl rfl rfl
  have he : ContDiffAt ℝ 16 h.η (pole G A) := h.η_c.contDiffAt
  exact ((pullZ hg c).of_le (by norm_num)).sub
    (((pullZ he c).of_le (by norm_num)).mul (h.H₂_c G A))
@[simp] lemma Z0 (G A : ℝ) : h.Z (ref G A) = 0 := by
  rw [Z,viewZ_ref,h.H₂0,mul_zero,_root_.sub_zero,h.G_face rfl rfl rfl,zero_mul]

lemma correction_c (G A : ℝ) : ContDiffAt ℝ 4 h.correction (ref G A) :=
  (slope_c (n := 4) (h.Z_c G A)).sub (((h.Z_c G A).of_le (by norm_num)).mul
    ((slope_c (n := 4) (h.J_c G A)).div ((h.J_c G A).of_le (by norm_num))
      (by rw [h.J0];exact h.U0.ne')))

lemma T_c (G A : ℝ) : ContDiffAt ℝ 4 h.T (ref G A) :=
  ((h.Z_c G A).of_le (by norm_num)).sub
    (((pullF h.m_c c G A).of_le (by norm_num)).mul (h.correction_c G A))

lemma canonical (G A : ℝ) : ∀ᶠ q in 𝓝 (ref G A), h.Solves q.2 q.1 →
    h.allowed (viewZ c q) →
    h.num (viewZ c q) = -h.R₀ q.2*h.Z q + h.η (viewZ c q)*q.2.1.1.2*h.J q := by
  have ht : Tendsto (@Prod.snd Mix Data) (𝓝 (ref G A)) (𝓝 (seed G A)) :=
    continuousAt_snd.tendsto
  filter_upwards [ht.eventually (h.split_H G A)] with q hh hs hv
  rw [h.decompose,viewZ,hh q.1 hs hv,Z,viewZ,R₀]
  ring

end Pair
end CrossZero.UpperArc.Corner
