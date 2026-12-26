module

public import CrossZero.OrdinaryPerturb
public import CrossZero.PatternInterval

@[expose] public section

/-! Strict signs at a regular cut, including a cut at which
the leading derivative is zero. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.UpperArc
variable {β d n a b u v j s r l y : ℝ}

def CutSigns (β d n : ℝ) :=
  (0 ≤ β → 0 ≤ n → 0 < d) ∧ (β ≤ 0 → n ≤ 0 → d < 0)

lemma cut_positive (hu : u < 0) (hj : j < 0) (hd : 0 < u*s-v*j)
    (h : 0 < |a|+|b|) (hb : 0 ≤ b) (hn : 0 ≤ a*j+b*s) : 0 < a*u+b*v := by
  by_contra! hh
  have h₁ := mul_nonpos_of_nonpos_of_nonneg hu.le hn
  have h₂ := mul_nonneg_of_nonpos_of_nonpos hj.le hh
  have he : b = 0 := le_antisymm (nonpos_of_mul_nonpos_right
    (show (u*s-v*j)*b ≤ 0 by linarith) hd) hb
  subst b
  rw [zero_mul,add_zero] at hh hn
  have ha := le_antisymm (nonpos_of_mul_nonneg_left hn hj) (nonneg_of_mul_nonpos_left hh hu)
  simp [ha] at h

lemma cut_signs (hu : u < 0) (hj : j < 0) (hd : 0 < u*s-v*j)
    (h : 0 < |a|+|b|) : CutSigns b (a*u+b*v) (a*j+b*s) := by
  refine ⟨cut_positive hu hj hd h,?_⟩
  intro hb hn
  have ht := cut_positive (a := -a) (b := -b) hu hj hd
    (by simpa only [abs_neg] using h) (neg_nonneg.mpr hb) (by linarith)
  linarith

lemma CutSigns.to_prefix {D : ℝ → ℝ} (h : CutSigns b d n)
    (hb : 0 < r) (he : β = r*b)
    (hu : 0 < u) (hd : d = u*D y) (hv : 0 < v) (hn : u*deriv D y = v*n) :
    Peak.Prefix D β y := by
  rw [he]
  constructor
  · intro h₁ h₂
    have hh := h.1 (nonneg_of_mul_nonneg_right h₁ hb)
      (nonneg_of_mul_nonneg_right (hn ▸ mul_nonneg hu.le h₂ : 0 ≤ v*n) hv)
    rw [hd] at hh
    exact pos_of_mul_pos_right hh hu.le
  intro h₁ h₂
  have hh := h.2 (nonpos_of_mul_nonpos_right h₁ hb)
    (nonpos_of_mul_nonpos_right (hn ▸ mul_nonpos_of_nonneg_of_nonpos hu.le h₂ : v*n ≤ 0) hv)
  rw [hd] at hh
  exact neg_of_mul_neg_right hh hu.le

namespace Center
variable {R D N : Data → ℝ} {k T G A c C : ℝ}

theorem Coeffs.cut (hd : Coeffs R (origin a k T G A) u v)
    (hn : Coeffs N (origin a k T G A) j s) (hu : u < 0) (hj : j < 0)
    (hdet : 0 < u*s-v*j) (hC : 0 < C) (c : ℝ) (D : Data → ℝ) :
    ∀ᶠ x in 𝓝 (origin a k T G A,(0:ℝ)), 0 < rad x.1 → 0 < size x.1 →
      |x.2| ≤ scale c x*size x.1 → |D x-R x| ≤ C*|x.2| → CutSigns (coef x.1) (D x) (N x) := by
  obtain ⟨U,V,hU,hV,he⟩ := hd.refine hC.le c D
  obtain ⟨J,S,hJ,hS,hf⟩ := hn.refine (le_refl 0) c N
  have ht := (hU.mul hS).sub (hV.mul hJ)
  filter_upwards [he,hf,hU.eventually (gt_mem_nhds hu),hJ.eventually (gt_mem_nhds hj),
    ht.eventually (lt_mem_nhds hdet)] with x hx hy h₁ h₂ h₃ hr hsize hh hδ
  rw [hx hr hsize hh hδ,hy hr hsize hh (by simp)]
  exact cut_signs h₁ h₂ h₃ hsize

end Center
end CrossZero.UpperArc
