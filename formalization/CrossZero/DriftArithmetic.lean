module

public import CrossZero.CenterDivision

@[expose] public section

/-! Absorption into the physical phase defect. All powers are
ordinary natural powers, with a free exponent N. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.UpperArc.Center
open Horizontal Defect
variable {N : ℕ} {a k c T : ℝ} {x : Family}

lemma absorb {m d L A G U V : ℝ} (hm : 0 < m)
    (hL : 0 < L) (he : d*L+m^(N+2)*(A*U+G*V) = 0)
    (hu : m^2*|U| ≤ c^(N+1)*L) (hv : m*|V| ≤ c^(N+3)*L) :
    |d| ≤ (c*m)^N*(c*|A| + c^3*m*|G|) := by
  have h : |d| * L = m^(N+2)*|A*U+G*V| := by
    have hh := congrArg abs (eq_neg_of_add_eq_zero_left he)
    rwa [abs_mul,abs_of_pos hL,abs_neg,abs_mul,abs_of_pos (pow_pos hm _)] at hh
  apply le_of_mul_le_mul_right _ hL
  calc
    |d| * L ≤ m^(N+2)*(|A| * |U|+|G| * |V|) := by
      rw [h,← abs_mul,← abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (pow_pos hm _).le
    _ = m^N*(|A| * (m^2*|U|) + m*|G| * (m*|V|)) := by ring
    _ ≤ m^N*(|A| * (c^(N+1)*L) + m*|G| * (c^(N+3)*L)) := by gcongr
    _ = _ := by ring

lemma exact_phase (hc : 0 < c) (a k T : ℝ) :
    ∀ᶠ x in 𝓝 (atLimit a k,T), 0 < x.1.m →
      (x.1.actual c).phaseDefect =
        c*|(center c x).1.2| + c^3*x.1.m*|x.1.a*(center c x).1.1.2| := by
  filter_upwards [(baseOf_c (r := 1)).continuous.continuousAt.eventually (ok c k T)] with x hx hm
  have hh := defect hx hc hm x.1.a (center c x).1.1.2 (center c x).1.2 x.1.δ
  change ((adjust c (center c x)).1.actual c).phaseDefect = _ at hh
  rw [adjust_center] at hh
  exact hh

lemma drift_near (hc : 0 < c) (N : ℕ) {L U V : Family → ℝ}
    (hl : ContinuousAt L (atLimit a k,T)) (hu : ContinuousAt U (atLimit a k,T))
    (hv : ContinuousAt V (atLimit a k,T)) (hL : 0 < L (atLimit a k,T)) :
    ∀ᶠ x in 𝓝 (atLimit a k,T), 0 < x.1.m →
      x.1.δ*L x + x.1.m^(N+2) * ((center c x).1.2*U x+x.1.a*(center c x).1.1.2*V x) = 0 →
      |x.1.δ| ≤ (c*x.1.m)^N * (x.1.actual c).phaseDefect := by
  have hm : ContinuousAt (fun x : Family => x.1.m) (atLimit a k,T) := continuousAt_fst.fst.fst
  have ha := ((hm.pow 2).mul hu.abs).eventually_lt (hl.const_mul (c^(N+1)))
    (by simpa using mul_pos (pow_pos hc (N+1)) hL)
  have hb := (hm.mul hv.abs).eventually_lt (hl.const_mul (c^(N+3)))
    (by simpa using mul_pos (pow_pos hc (N+3)) hL)
  filter_upwards [ha,hb,hl.eventually (lt_mem_nhds hL),exact_phase hc a k T]
    with x hx hy hz he hm hd
  rw [he hm]
  exact absorb hm hz hd hx.le hy.le

end CrossZero.UpperArc.Center
