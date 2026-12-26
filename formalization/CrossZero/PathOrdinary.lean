module

public import CrossZero.PathBounded

@[expose] public section

/-! The entire interior band is ordinary for the chosen path.
The scale of the turn may be much smaller than the saddle scale. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Transition
open Horizontal UpperArc
variable {a b c h r v t y u g δ s β ε γ ξ θ Q : ℝ} {p : Settings}

lemma foot_test {T : ℝ} (h : Regular (-a^2) T) (v : ℝ) :
    0 < (foot v (-a^2) T)^2 + v*foot v (-a^2) T - a^2 := by
  have hp := h.foot_pos v
  have hh := (h.foot_spec v).1.2 _ (right_mem_Icc.mpr (one_div_nonneg.mpr hp.le))
  rw [D] at hh
  field_simp at hh
  linarith

lemma path_ordinary (h : Regular (-a^2) 1) (ha : 0 ≤ a) (hg : -(1/16) ≤ g) :
    BothOrd (bounded a (-a^2) (-μ*a) (a^2*g)) 1 := by
  rw [ordinary_bounded_iff h]
  have h₀ : -(a^2/16) ≤ a^2*g := by nlinarith [mul_le_mul_of_nonneg_left hg (sq_nonneg a)]
  constructor
  · intro y hy
    have hp := h.foot_pos a
    have hh : a/2 < foot a (-a^2) 1 := by
      by_contra! h'
      nlinarith [foot_test h a,mul_nonneg (sub_nonneg.mpr h') hp.le,
        mul_nonneg (sub_nonneg.mpr h') ha]
    have ht := hh.trans_le hy
    unfold μ
    nlinarith [mul_nonneg ha (hp.le.trans hy),sq_pos_of_pos (sub_pos.mpr ht)]
  intro y hy
  have hp := h.foot_pos (-a)
  have hh : 3*a/2 < foot (-a) (-a^2) 1 := by
    by_contra! h'
    nlinarith [foot_test h (-a),mul_nonneg (sub_nonneg.mpr h') hp.le,
      mul_nonneg (sub_nonneg.mpr h') ha]
  have ht := hh.trans_le hy
  unfold μ
  nlinarith [mul_pos (sub_pos.mpr ht) (hp.trans_le hy),
    mul_nonneg ha (sub_nonneg.mpr ht.le)]

lemma band (hh : 0 < h) (hQ : 0 < Q) (he : 0 < ε) (ht : h^2*Q ≤ 1-ε) (g δ : ℝ) :
    Band 1 ε (params h g δ) Q := by
  change |h*Real.sqrt Q| ≤ 1 ∧ -1+ε ≤ -h^2*Q ∧ -h^2*Q ≤ 1
  rw [abs_of_pos (mul_pos hh (Real.sqrt_pos_of_pos hQ))]
  have he' : (h*Real.sqrt Q)^2 = h^2*Q := by rw [mul_pow,Real.sq_sqrt hQ.le]
  exact ⟨by nlinarith,by linarith,by nlinarith [mul_pos (sq_pos_of_pos hh) hQ]⟩

end CrossZero.Transition
