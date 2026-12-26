module

public import CrossZero.CuspSpeed

@[expose] public section

/-! A lower estimate on a short interval whose length is the entry
speed divided by r. It remains effective when that speed tends to zero. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Cusp
open Horizontal
variable {K : Set BasePoint} {n N : ℕ} {b : Chart K (n+1)} {W : Weight b (N+1)}
  {p : Settings} {x : BasePoint} {c a k θ l r u v y : ℝ}

open MeasureTheory
variable {s C : ℝ}

lemma short_integral {f : ℝ → ℝ} {l a A : ℝ} (hl : l ≤ a) (ha : a ≤ 1)
    (hc : ContinuousOn f (Icc l 1)) (hp : ∀ u ∈ Icc l 1, 0 ≤ f u)
    (he : ∀ u ∈ Icc l a, A ≤ f u) : (a-l)*A ≤ ∫ u in l..(1:ℝ), f u := by
  have h₁ := (hc.mono (Icc_subset_Icc le_rfl ha)).intervalIntegrable_of_Icc (μ := volume) hl
  have h₂ := (hc.mono (Icc_subset_Icc hl le_rfl)).intervalIntegrable_of_Icc (μ := volume) ha
  have hh := intervalIntegral.integral_mono_on (f := fun _ => A) hl
    intervalIntegrable_const h₁ he
  rw [intervalIntegral.integral_const,smul_eq_mul] at hh
  rw [← intervalIntegral.integral_add_adjacent_intervals h₁ h₂]
  exact hh.trans (le_add_of_nonneg_right (intervalIntegral.integral_nonneg ha
    fun u hu => hp u ⟨hl.trans hu.1,hu.2⟩))

def lower (C : ℝ) := 1/(2*(1+C)^2)

lemma lower_pos (hC : 0 < C) : 0 < lower C := by unfold lower;positivity

lemma cost_lower (hc : 0 < c) (hm : 0 < p.m) (hl : l ∈ Ioo (0:ℝ) 1)
    (ha : allowed b c p l 1) (h : Mild b c p) (hG : ∀ u ∈ Icc l 1, 1/2 < G b c θ (ray p u))
    (hr : 0 < r) (hs : 0 < s) (he : b.full c p l = r^2*s)
    (h₁ : l+r*s ≤ 1) (hC : 0 < C) (h₂ : 3*(l+r*s)-p.b ≤ C*r) :
    lower C ≤ (c*r)^2*r*s*deriv (fun t => b.cost c (shift p θ t) l 1) 0 := by
  obtain ⟨hd,ht⟩ := cost_law hc hm hl ha θ
  have hp (u) (hu : u ∈ Icc l 1) := full_pos hc hm.le (hl.1.trans_le hu.1) (ha u hu)
  have hn (u) (hu : u ∈ Icc l 1) : 0 ≤ changeRate b c θ p u :=
    div_nonneg (le_trans (by norm_num) (hG u hu).le) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  let A := ((1:ℝ)/2)/(c^2*((1+C)*r^2*s)^2)
  have hs' (u) (hu : u ∈ Icc l (l+r*s)) : A ≤ changeRate b c θ p u := by
    have hv : u ∈ Icc l 1 := ⟨hu.1,hu.2.trans h₁⟩
    have h₃ : b.full c p u ≤ (1+C)*r^2*s := by
      apply (h.upper hm hl.1 hu.1 hv.2).trans
      rw [he]
      have hg := mul_le_mul (show 3*u-p.b ≤ C*r by linarith [hu.2])
        (show u-l ≤ r*s by linarith [hu.2]) (sub_nonneg.mpr hu.1) (mul_pos hC hr).le
      linarith
    apply (div_le_div_of_nonneg_left (by norm_num : 0 ≤ (1:ℝ)/2)
      (mul_pos (sq_pos_of_pos hc) (sq_pos_of_pos (hp u hv)))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hp u hv).le h₃ 2) (sq_nonneg c))).trans
    exact div_le_div_of_nonneg_right (hG _ hv).le (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hi := short_integral (le_add_of_nonneg_right (mul_pos hr hs).le) h₁ ht hn hs'
  rw [hd.deriv]
  apply le_trans _ (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ (c*r)^2*r*s))
  unfold lower A
  rw [add_sub_cancel_left]
  exact le_of_eq (by field_simp)

end CrossZero.Cusp
