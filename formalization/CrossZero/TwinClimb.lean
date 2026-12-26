module

public import CrossZero.TwinWindow

@[expose] public section

/-! The signed logarithmic barrier for the physical test on the
whole window. At the outer turn both denominators are small. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.UpperArc.Twin
open Horizontal
variable {N : ℕ} {v c a k T M s y β γ κ ε μ L η : ℝ} {x : Data}
  {b : Chart (outer M) (3+1)} {w : Weight b (N+1)}
  {f : Side w c v a k T} {g : Side w c v (-a) k T}

lemma climb (he : 0 < ε) (hu : 0 < μ) (hl : 0 < L) (hη : 0 < η)
    (hm : 0 < mag x) (hr : 0 < radius x)
    (hw : ∀ t ∈ Icc s y, Window f g κ ε μ L (level x t))
    (hb : Both f g (zoom (zoomAt x y)))
    (h₁ : leftP f (level x y) ≤ η) (h₂ : rightP g (level x y) ≤ η)
    {σ : ℝ} (hn : ∀ t ∈ Icc s y, ε*mag x*(y-t) ≤ σ*bracket f g (level x t)) :
    Climb (fun t => σ*score c x t) s y η (μ*ε/(L+1)^2*mag x) := by
  intro t ht
  have hi := inward (x := x) (fun u h => (hw u h).valid) hr hb ht
  obtain ⟨hp,hq,d,hd,hv⟩ := score_deriv hr hi
  have hc := (hw t ht).size
  have hm' := hu.trans_le hc
  have ha : μ*ε*mag x*(y-t) ≤ σ*d*(leftP f (level x t)*rightP g (level x t)) := by
    have hi' : mult (level x t)*bracket f g (level x t) = numerator f g (zoomAt x t) :=
      mul_div_cancel₀ _ hm'.ne'
    rw [mul_assoc σ,hv,← hi']
    have hh := mul_le_mul hc (hn t ht)
      (mul_nonneg (mul_pos he hm).le (sub_nonneg.mpr ht.2)) hm'.le
    convert hh using 1 <;> ring
  have hh := climb_rate hp hq hm (mul_pos hu he) ht.2 hη (add_pos hl one_pos) ha
    (fun h => ⟨slow_loss (fun u h => (hw u h).left) h₁ ht h,
      slow_loss (fun u h => (hw u h).right) h₂ ht h⟩)
  exact ⟨σ*d,hd.const_mul σ,hh⟩

lemma signed_climb (he : 0 < ε) (hu : 0 < μ) (hl : 0 < L) (hη : 0 < η)
    (hm : 0 < mag x) (hr : 0 < radius x)
    (hw : ∀ t ∈ Icc s y, Window f g κ ε μ L (level x t))
    (hb : Both f g (zoom (zoomAt x y)))
    (h₁ : leftP f (level x y) ≤ η) (h₂ : rightP g (level x y) ≤ η)
    (hn : Dominates (bracket f g) x s y ε) :
    ∃ σ : ℝ, |σ| = 1 ∧ Climb (fun t => σ*score c x t) s y η (μ*ε/(L+1)^2*mag x) := by
  rcases hn with h|h
  · exact ⟨1,abs_one,climb he hu hl hη hm hr hw hb h₁ h₂ (by simpa using h)⟩
  · exact ⟨-1,by simp,climb he hu hl hη hm hr hw hb h₁ h₂ (by simpa using h)⟩

lemma end_sign (hκ : 0 < κ) (he : 0 < ε) (hu : 0 < μ) (hl : 0 < L) (hη : 0 < η)
    (hm : 0 < mag x) (hr : 0 < radius x)
    (hw : ∀ t ∈ Icc s y, Window f g κ ε μ L (level x t))
    (hb : Both f g (zoom (zoomAt x y)))
    (h₁ : leftP f (level x y) ≤ η) (h₂ : rightP g (level x y) ≤ η)
    {C R : ℝ} (hR : 0 < R) (hη' : η < R) (hC : C < μ*ε/(L+1)^2*(Real.log R-Real.log η))
    (hy : y-s ∈ Icc R 1) (ha : 0 ≤ tilt x) (hδ : |drift x| ≤ c*radius x*mag x)
    (hh : |score c x s| ≤ C*mag x) (hz : score c x y = 0) :
    0 < tilt x ∧ 0 < numerator f g (zoomAt x y) := by
  have h₀ : 0 < tilt x ∧ 0 < bracket f g (level x y) := by
    by_contra hn
    have h := control_interval hκ he hy.2 (fun t ht => (hw t ht).rate) hm ha hδ hn
    obtain ⟨σ,hσ,hc⟩ := signed_climb he hu hl hη hm hr hw hb h₁ h₂ h
    exact hc.exclude hη hR hη' hy.1 (by positivity) hm hC (by simpa [abs_mul,hσ] using hh)
      (by simp [hz])
  have hp := hu.trans_le (hw y (right_mem_Icc.mpr (by linarith [hy.1]))).size
  exact ⟨h₀.1,(div_pos_iff_of_pos_right hp).mp h₀.2⟩

end CrossZero.UpperArc.Twin
