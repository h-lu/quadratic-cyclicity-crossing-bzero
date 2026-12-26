module

public import CrossZero.ActionRate

@[expose] public section

/-! A bound uniform also when the entrance is much smaller than
the coefficient scale. The only lower bound is on the elementary
quadratic, not on a dynamical correction or on the actual orbit. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.Horizontal
variable {n : ℕ} {K : Set BasePoint} {c r u l C ρ : ℝ} {p : Settings}

def Lower (r ρ : ℝ) (p : Settings) (l : ℝ) :=
  ∀ u ∈ Icc l 1, ρ*(u^2+r^2) ≤ quadratic p u

lemma lower_pos (hρ : 0 < ρ) (hu : 0 < u) (hq : ρ*(u^2+r^2) ≤ quadratic p u) :
    0 < quadratic p u := lt_of_lt_of_le (by positivity) hq

lemma elementary_bound {m A X Y δ : ℝ} (hρ : 0 < ρ) (hu : 0 < u) (hm : 0 < m)
    (hr : m ≤ r) (ha : |A| ≤ C) (hx : ρ*(u^2+r^2) ≤ X) (hy : ρ/2*(u^2+r^2) ≤ Y) :
    |δ*(r^2/Y)*(u*(m+u)/X)*A| ≤ |δ| *(2/ρ)*(2/ρ)*C := by
  have hx' : 0 < X := lt_of_lt_of_le (by positivity) hx
  have hy' : 0 < Y := lt_of_lt_of_le (by positivity) hy
  have h1 : r^2/Y ≤ 2/ρ := by
    rw [div_le_div_iff₀ hy' hρ]
    nlinarith [mul_nonneg hρ.le (sq_nonneg u)]
  have h2 : u*(m+u)/X ≤ 2/ρ := by
    rw [div_le_div_iff₀ hx' hρ]
    have hle : u*(m+u) ≤ 2*(u^2+r^2) := by
      nlinarith [sq_nonneg (r-u),mul_le_mul_of_nonneg_left hr hu.le,sq_nonneg r]
    nlinarith [mul_le_mul_of_nonneg_right hle hρ.le]
  rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ r^2/Y by positivity),
    abs_of_nonneg (show 0 ≤ u*(m+u)/X by positivity)]
  gcongr

namespace Chart
variable {b : Chart K n}

lemma full_lower (hρ : 0 < ρ) (ha : |b.pureCorrection c (ray p u)| ≤ C)
    (hd : |p.δ| *C ≤ ρ/2) (hq : ρ*(u^2+r^2) ≤ quadratic p u) :
    ρ/2*(u^2+r^2) ≤ b.full c p u := by
  have hh : |p.δ*b.pureCorrection c (ray p u)| ≤ ρ/2 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left ha (abs_nonneg _)).trans hd
  unfold full
  nlinarith [mul_le_mul_of_nonneg_left (abs_le.mp hh).1 (sq_nonneg u),
    mul_nonneg hρ.le (sq_nonneg r)]

lemma rate_bound (hc : 0 < c) (hρ : 0 < ρ) (hu : 0 < u) (hm : 0 < p.m)
    (hr : p.m ≤ r) (hd : |p.δ| *C ≤ ρ/2)
    (hb : |b.pureCorrection c (ray p u)| ≤ C ∧ |b.driftCorrection c (ray p u)| ≤ C)
    (hq : ρ*(u^2+r^2) ≤ quadratic p u) :
    0 < b.heightSpeed c p u ∧
    |(c*r)^2*b.rate c p u+(c*r)^2*logRate p u-pureRate r p u| ≤ |p.δ| *(2/ρ)*(2/ρ)*C := by
  have h0 := full_lower hρ hb.1 hd hq
  have h1 : 0 < b.full c p u := lt_of_lt_of_le (by positivity) h0
  have hs := (add_pos hm hu).ne'
  rw [heightSpeed,b.pi_full c hs,b.rate_split hc hu hs (lower_pos hρ hu hq) h1 r]
  exact ⟨by positivity,elementary_bound hρ hu hm hr hb.2 hq h0⟩

end Chart
end CrossZero.Horizontal
