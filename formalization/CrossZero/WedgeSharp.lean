module

public import CrossZero.WedgeTube

@[expose] public section

/-! Theorem 2 in the whole sector of strictly subcritical tilt.
Both universal height and prescribed-sequence conclusions are included. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc
open Horizontal
variable {ι : Type*} {F : Filter ι} {P : ι → Params} {h u L : ι → ℝ}
    {a k T c v M m β γ : ℝ} {Z : ι → Zoom}
open Saddle
variable {A Q : ℝ} {p : Params} {U : Ultrafilter ι}

lemma Wedge.not_three {B α : ℝ} (hk : 0 ≤ k) (hB : B < 1/16)
    (ha : |α| ≤ A*Real.sqrt k) (hA : A ≤ 2) : bound B k α ≤ 2 := by
  have hn : ¬(α ≠ 0 ∧ k < 0 ∧ Bstar k < B) := fun h => (not_lt_of_ge hk) h.2.1
  have hr : ¬(α ≠ 0 ∧ 0 < B ∧ 0 ≤ k ∧ k < kInf B α) := by
    rintro ⟨_,hb,_,he⟩
    have hs := ha.trans (mul_le_mul_of_nonneg_right hA (Real.sqrt_nonneg k))
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hs 2
    rw [sq_abs,mul_pow,Real.sq_sqrt hk] at hsq
    have h₁ : B*(1+B)*4 ≤ (1-B)*(1+2*B)^2 := by
      have h := mul_le_mul_of_nonneg_left
        (show 1 ≤ (1+2*B)^2 by nlinarith) (show 0 ≤ 1-B by linarith)
      nlinarith [mul_le_mul_of_nonneg_left hB.le hb.le]
    have hd : 0 < (1-B)*(1+2*B)^2 :=
      mul_pos (by linarith) (by positivity)
    have hu := (lt_div_iff₀ hd).mp he
    linarith [mul_le_mul_of_nonneg_right h₁ hk,
      mul_le_mul_of_nonneg_left hsq (show 0 ≤ B*(1+B) by positivity)]
  rw [bound,ite_eq_right hn,ite_eq_right hr]
  split_ifs <;> decide

theorem Wedge.sharp (hA : A ≤ 2) {B k α : ℕ → ℝ} (hB : Tendsto B atTop (𝓝 0))
    (hk : Tendsto k atTop (𝓝 0)) (ha : Tendsto α atTop (𝓝 0))
    (h : ∀ᶠ j in atTop, 0 ≤ k j ∧ |α j| ≤ A*Real.sqrt (k j)) :
    ∃ b δ : ℕ → ℝ, Tendsto b atTop (𝓝 0) ∧ Tendsto δ atTop (𝓝 0) ∧
      ∀ ε > 0, ∀ᶠ j in atTop, Realizes (Y (B j) (k j) (α j) (b j) (δ j))
        H (bound (B j) (k j) (α j)) ε := by
  apply Mixed.sharp_below_three hB hk ha
  filter_upwards [h,hB.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/16))] with j hj hbj
  exact Wedge.not_three hj.1 hbj hj.2 hA

end CrossZero.UpperArc
