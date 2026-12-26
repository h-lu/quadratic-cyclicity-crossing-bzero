module

public import CrossZero.CornerLeftValue

@[expose] public section

/-! Separate the signed root displacement from the quadratic
defect before dividing on the centre locus. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Corner
open Horizontal Fiber Saddle
variable {c s t u v a w κ y : ℝ} {p : Settings} {x : Family} {z : Zoom}

variable {K : Set BasePoint} {N : ℕ} {b : Chart K (8+1)}
  {W : Weight b (N+1)} {M : ℝ}
open Peak (atTime)

open Center
open Peak (onAxis zoom_onAxis adjustTime)
open Pole (lin quad rest split_axes axisSlice)
namespace Pair
variable (h : Pair W c v) {G₀ A₀ : ℝ} {y : Data}
variable {q : Signal} {R : Signal → ℝ} {n : ℕ}

def K₀ (y : Data) := y.1.1.1.1.1.2
def gain₀ (c : ℝ) (y : Data) := Mixed.gain (coeff c y.1.1.1.1)
def scale₀ (y : Data) := h.e.measure (zoom (chartZ c y)).1
def leading₀ (c : ℝ) (y : Data) := edgeFactor c (chartZ c y)
def edgeDelta (y : Data) :=
  h.edgeStep (chartZ c y)/h.scale₀ y - leading₀ c y/gain₀ c y

@[simp] lemma K₀0 (G A : ℝ) : K₀ (seed G A) = 0 := rfl
@[simp] lemma gain₀0 (c G A : ℝ) : gain₀ c (seed G A) = 1 := by
  change Mixed.gain (coeff c (basePt 0 0)) = 1
  rw [coeff0,Mixed.gain_zero]
@[simp] lemma scale₀0 (G A : ℝ) : h.scale₀ (seed G A) = 1 := by
  rw [scale₀,seed_Z,zoom_pole];exact h.e.measure0
@[simp] lemma leading₀0 (c G A : ℝ) : leading₀ c (seed G A) = 1 := by
  rw [leading₀,seed_Z,edgeFactor0]

@[fun_prop] lemma K₀_c {n : ℕ∞ω} : ContDiff ℝ n K₀ := by unfold K₀;fun_prop

lemma gain₀_c (c G A : ℝ) : ContDiffAt ℝ 7 (gain₀ c) (seed G A) := by
  have hi : ContDiffAt ℝ 7 Mixed.gain (coeff c (basePt 0 0)) := by
    rw [coeff0];exact Mixed.gain_smooth.of_le (by simp)
  exact hi.comp (seed G A) (f := fun x : Data => coeff c x.1.1.1.1)
    ((coeff_c c).contDiffAt.comp _ contDiffAt_fst.fst.fst.fst)
lemma scale₀_c (G A : ℝ) : ContDiffAt ℝ 7 h.scale₀ (seed G A) := by
  have hh : ContDiffAt ℝ 7 h.e.measure origin := h.e.measure_c.of_le (by norm_num)
  rw [show origin = (zoom (chartZ c (seed G A))).1 by rw [seed_Z,zoom_pole]] at hh
  exact hh.comp _ (f := fun y => (zoom (chartZ c y)).1)
    (zoom_c.fst.contDiffAt.comp _ (f := chartZ c) (seed_c c G A 7))
lemma leading₀_c (c G A : ℝ) : ContDiffAt ℝ 7 (leading₀ c) (seed G A) := by
  have hh := edgeFactor_c c G A
  rw [← seed_Z c] at hh
  exact hh.comp _ (f := chartZ c) (seed_c c G A 7)

lemma edge_affine : Affine h.edgeDelta (-h.f.U tip) 0 := by
  have hv (G A : ℝ) : h.edgeDelta (seed G A) = (1-A)*h.f.U tip-1 := by
    rw [edgeDelta,seed_Z,h.edgeStep0,scale₀0,gain₀0,leading₀0,div_one,div_one]
  refine ⟨fun G A => ?_,fun G A => by rw [hv,hv];ring⟩
  have hh := h.edgeStep_c G A
  rw [← seed_Z c] at hh
  exact (((hh.comp _ (f := chartZ c) (seed_c c G A 7)).div (h.scale₀_c G A)
    (by rw [scale₀0];norm_num)).sub ((leading₀_c c G A).div (gain₀_c c G A)
      (by rw [gain₀0];norm_num))).of_le (by norm_num)

lemma signed (G A : ℝ) : ∀ᶠ y in 𝓝 (seed G A),
    0 < h.scale₀ y ∧ -K₀ y = h.edgeTime (chartZ c y)*h.scale₀ y :=
  (seed_f c G A).fst_nhds.eventually (h.e.measure_pos.and h.e.signed)

lemma delta_formula (G A : ℝ) : ∀ᶠ y in 𝓝 (seed G A),
    h.edgeValue (chartZ c y) = y.1.1.2*leading₀ c y + -K₀ y*h.edgeDelta y := by
  filter_upwards [h.signed G A] with y hh
  have hg : (chartZ c y).2.1.g = y.1.1.2 + K₀ y/gain₀ c y := rfl
  rw [h.at_signed,edgeDelta,hg,mul_sub,show -K₀ y*(h.edgeStep (chartZ c y)/h.scale₀ y) =
      h.edgeTime (chartZ c y)*h.edgeStep (chartZ c y) by rw [hh.2,mul_assoc,mul_div_cancel₀ _ hh.1.ne']]
  unfold leading₀
  simp only [div_eq_mul_inv]
  ring

end Pair
end CrossZero.UpperArc.Corner
