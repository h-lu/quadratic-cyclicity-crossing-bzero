module

public import CrossZero.PeakBalance

@[expose] public section

/-! Absorb a uniformly drift-sized error into the two centred
coefficients. Only continuity at the scale-zero base is needed. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.UpperArc.Center
open Peak
variable {D R : Data → ℝ} {a k T G A c C l m : ℝ}

def clipped (x : Axes) (y h : ℝ) :=
  if 0 < size x ∧ |y| ≤ h*size x then y/size x else 0

lemma clipped_le (x : Axes) (y h : ℝ) : ‖clipped x y h‖ ≤ |h| := by
  rw [Real.norm_eq_abs,clipped]
  split
  next hh =>
    rw [abs_div,abs_of_pos hh.1]
    exact ((div_le_iff₀ hh.1).mpr hh.2).trans (le_abs_self _)
  next => rw [abs_zero];exact abs_nonneg _

lemma Coeffs.refine (hd : Coeffs R (origin a k T G A) l m)
    (hC : 0 ≤ C) (c : ℝ) (D : Data → ℝ) :
    ∃ P Q : Data → ℝ, Tendsto P (𝓝 (origin a k T G A,(0:ℝ))) (𝓝 l) ∧
      Tendsto Q (𝓝 (origin a k T G A,(0:ℝ))) (𝓝 m) ∧
      ∀ᶠ x in 𝓝 (origin a k T G A,(0:ℝ)), 0 < rad x.1 → 0 < size x.1 →
        |x.2| ≤ scale c x*size x.1 → |D x - R x| ≤ C*|x.2| →
          D x = x.1.2*P x + coef x.1*Q x := by
  obtain ⟨U,V,W,hU,hV,hW,hu,hv,he⟩ := hd
  let p := (origin a k T G A,(0:ℝ))
  let E (x : Data) := D x - R x + x.2*W x
  let B (x : Data) := (C+|W x|)*scale c x
  let u (x : Data) := clipped x.1 (E x) (B x)
  have hs : ContinuousAt (scale c) p :=
    continuousAt_const.mul ((rad_c (n := 1)).continuous.continuousAt.comp continuousAt_fst)
  have hb : ContinuousAt B p := (continuousAt_const.add hW.abs).mul hs
  have ht : Tendsto u (𝓝 p) (𝓝 0) := by
    have hz : |B p| = 0 := by simp [B,p,scale]
    exact squeeze_zero_norm (fun x => clipped_le _ _ _) (hz ▸ hb.abs.tendsto :
      Tendsto (fun x => |B x|) (𝓝 p) (𝓝 0))
  refine ⟨fun x => U x+signedPart x.1.2 (u x),fun x => V x+signedPart (coef x.1) (u x),?_,?_,?_⟩
  · rw [← hu,← add_zero (U _)]
    exact hU.tendsto.add (signedPart_t ht)
  · rw [← hv,← add_zero (V _)]
    exact hV.tendsto.add (signedPart_t ht)
  filter_upwards [he] with x hx hr hm hh hδ
  have hw : |E x| ≤ B x*size x.1 := by
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    have h := mul_le_mul_of_nonneg_left hh (add_nonneg hC (abs_nonneg (W x)))
    unfold B
    linarith
  have hj : size x.1 * u x = E x := by
    rw [show u x = E x/size x.1 from ite_eq_left ⟨hm,hw⟩,mul_div_cancel₀ _ hm.ne']
  rw [mul_add,mul_add,signedPart_mul,signedPart_mul]
  unfold size E at hj
  linear_combination -hj + hx hr

end CrossZero.UpperArc.Center
