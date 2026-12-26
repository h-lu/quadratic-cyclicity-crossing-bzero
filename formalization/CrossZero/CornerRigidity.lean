module

public import CrossZero.CornerLeftProfile

@[expose] public section

/-! Uniqueness at a weakly expanding endpoint of the strong fibre.
Dividing the squared defect by distance allows the cofactor to change sign. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Corner
open Horizontal Fiber Saddle
variable {c s t u v a w κ y : ℝ} {p : Settings} {x : Family} {z : Plane}

variable {r : Frame c}

variable {e : End c} {g : Graph c} {d : Factor e r.g}

variable {K : Set BasePoint} {n N : ℕ} {b : Chart K (8+1)}
  {M : ℝ}

namespace Left
variable {q s₀ v₀ : ℝ} {y₀ : Trial}

variable {l τ β b₀ m : ℝ}


lemma forced_zero {F : ℝ → ℝ} {d : ℝ} (hd : 0 < d) (hk : 0 < κ)
    (h0 : F 0 = 0) (hD : ∀ t ∈ Icc 0 κ, DifferentiableAt ℝ F t)
    (h : ∀ t ∈ Ioo 0 κ, ∃ b : ℝ, 0 < d + 2*b ∧
      deriv F t * (-d*t) = b*F t) :
    F κ = 0 := by
  let J (t : ℝ) := F t^2/t
  have hj : J 0 = 0 := div_zero _
  have hc : ContinuousOn J (Icc 0 κ) := by
    intro t ht
    apply ContinuousAt.continuousWithinAt
    rcases eq_or_ne t 0 with rfl|hne
    · rw [continuousAt_iff_punctured_nhds,hj]
      have hv := ((hD 0 (left_mem_Icc.mpr hk.le)).hasDerivAt.pow 2).tendsto_slope
      rw [show _root_.slope (F ^ 2) 0 = J by ext t; simp [J,slope_def_field,h0]] at hv
      simpa [h0] using hv
    exact ((hD t ht).continuousAt.pow 2).div continuousAt_id hne
  have he : J κ = 0 := by
    apply radial_rigidity hk.le hj hc
    intro t ht
    obtain ⟨b,hb,he⟩ := h t ht
    have hp := ht.1
    have hd' := ((hD t (Ioo_subset_Icc_self ht)).hasDerivAt.pow 2).div
      (hasDerivAt_id' t) hp.ne'
    refine ⟨_,hd',mul_nonpos_of_nonpos_of_nonneg ?_ (div_nonneg (sq_nonneg _) hp.le)⟩
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    apply nonpos_of_mul_nonpos_right _ hd
    have hn := mul_nonneg hb.le (sq_nonneg (F t))
    norm_num
    linear_combination -2*F t*he + hn
  exact sq_eq_zero_iff.mp ((div_eq_zero_iff.mp he).resolve_right hk.ne')

def defect (τ l : ℝ) (z : Plane) := z.1+τ+l*z.2
def coeff (c : ℝ) (p : Settings) (τ l : ℝ) (z : Plane) :=
  C c p*z.2+l*(1+(c*p.m)^2*(τ-z.1))

lemma cojet (h : Triangle c p τ β l) (z : Plane) :
    Jet (defect τ l) z (field c (p,z)).2 (coeff c p τ l z * defect τ l z) := by
  have hi := Jet.identity z (field c (p,z)).2
  refine ((hi.fst.add (Jet.const _ _ τ)).add (hi.snd.scalar l)).change ?_
  simp only [field,G,H,C,A,Equator.force,Peak.n,Peak.b,Peak.B,Peak.d,h.drift,
    h.high,h.trace,h.low,h.poly,coeff,defect]
  linear_combination z.2*(line_ratio h)

end Left
end CrossZero.UpperArc.Corner
