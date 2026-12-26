module

public import CrossZero.AwayTube

@[expose] public section

/-! For any fixed bound on the normalized tilt, the second
three-cycle row is absent eventually. This includes the double root. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc
open Horizontal
variable {ι : Type*} {F : Filter ι} {P : ι → Params} {h u L : ι → ℝ}
    {a k T c v M m β γ : ℝ} {Z : ι → Zoom}
open Saddle
variable {A Q ε : ℝ} {p : Params} {U : Ultrafilter ι}

lemma Wedge.bound_two (A : ℝ) :
    ∀ᶠ B in 𝓝 (0:ℝ), ∀ k α, 0 ≤ k → |α| ≤ A*Real.sqrt k → bound B k α ≤ 2 := by
  have h₁ : ContinuousAt (fun B : ℝ => B*(1+B)*A^2) 0 := by fun_prop
  have h₂ : ContinuousAt (fun B : ℝ => (1-B)*(1+2*B)^2) 0 := by fun_prop
  filter_upwards [h₁.eventually_lt h₂ (by norm_num)] with B h k α hk ha
  have hn : ¬(α ≠ 0 ∧ k < 0 ∧ Bstar k < B) := fun hh => hk.not_gt hh.2.1
  have hr : ¬(α ≠ 0 ∧ 0 < B ∧ 0 ≤ k ∧ k < kInf B α) := by
    rintro ⟨_,hb,_,he⟩
    have hd : 0 < (1-B)*(1+2*B)^2 := lt_of_le_of_lt (by positivity) h
    have hs := pow_le_pow_left₀ (abs_nonneg _) ha 2
    rw [sq_abs,mul_pow,Real.sq_sqrt hk] at hs
    have hu := (lt_div_iff₀ hd).mp he
    linarith [mul_le_mul_of_nonneg_right h.le hk,
      mul_le_mul_of_nonneg_left hs (show 0 ≤ B*(1+B) by positivity)]
  rw [bound,ite_eq_right hn,ite_eq_right hr]
  split_ifs <;> decide

theorem Wedge.sharp_any (A : ℝ) {B k α : ℕ → ℝ} (hB : Tendsto B atTop (𝓝 0))
    (hk : Tendsto k atTop (𝓝 0)) (ha : Tendsto α atTop (𝓝 0))
    (h : ∀ᶠ j in atTop, 0 ≤ k j ∧ |α j| ≤ A*Real.sqrt (k j)) :
    ∃ b δ : ℕ → ℝ, Tendsto b atTop (𝓝 0) ∧ Tendsto δ atTop (𝓝 0) ∧
      ∀ ε > 0, ∀ᶠ j in atTop, Realizes (Y (B j) (k j) (α j) (b j) (δ j))
        H (bound (B j) (k j) (α j)) ε := by
  apply Mixed.sharp_below_three hB hk ha
  filter_upwards [h,hB.eventually (Wedge.bound_two A)] with j hj hbj
  exact hbj _ _ hj.1 hj.2

end CrossZero.UpperArc
