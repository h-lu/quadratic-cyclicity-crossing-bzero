module

public import CrossZero.CornerLeftSlope

@[expose] public section

/-! Constant and first-order terms of the left section at zero. -/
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

def edgeFactor (c : ℝ) (z : Zoom) := (1-scaleD c z*z.2.1.g)⁻¹
def edgeStep (z : Zoom) := h.leftSlope (fun _ => 0) (atTime z (h.edgeTime z))

lemma begin_value (z : Zoom) : h.pl (atTime z 0) = z.2.1.g*edgeFactor c z := by
  rw [pl,show zoom (atTime z 0) = ((zoom z).1,0) from rfl,h.L0,
    W.reduced_edge (Nat.succ_pos _),div_eq_mul_inv]
  rfl
lemma at_signed (z : Zoom) :
    h.edgeValue z = z.2.1.g*edgeFactor c z + h.edgeTime z*h.edgeStep z := by
  rw [edgeValue,h.secant (fun _ => 0),_root_.sub_zero]
  exact congrArg (· + h.edgeTime z*h.edgeStep z) (h.begin_value z)

@[simp] lemma edgeFactor0 (c G A : ℝ) : edgeFactor c (pole G A) = 1 := by
  simp [edgeFactor,scaleD]
lemma edgeFactor_c (c G A : ℝ) : ContDiffAt ℝ 7 (edgeFactor c) (pole G A) := by
  have ht : ContDiff ℝ 7 (fun z : Zoom => 1-scaleD c z*z.2.1.g) := by unfold Settings.g;fun_prop
  exact ht.contDiffAt.inv (by simp [scaleD])
lemma edgeStep_c (G A : ℝ) : ContDiffAt ℝ 7 h.edgeStep (pole G A) := by
  have hf := h.leftSlope_c (G₀ := G) (A₀ := A) (e := fun _ => 0) contDiffAt_const rfl
  have he : atTime (pole G A) (h.edgeTime (pole G A)) = pole G A := by rw [h.edgeTime0];rfl
  rw [← he] at hf
  exact hf.comp _ (f := fun z => atTime z (h.edgeTime z))
    (Peak.atTime_c.contDiffAt.comp _ (f := fun z => (z,h.edgeTime z))
      (contDiffAt_id.prodMk ((h.edgeTime_c G A).of_le (by norm_num))))

lemma at_zero_d (G A : ℝ) : HasDerivAt (fun t => h.pl (atTime (pole G A) t))
    ((1-A)*h.f.U tip) 0 := by
  have ht := (lastD_eq (n := 9) h.L_c).congr_deriv h.L_der
  have hd := (((ht.pow 2).sub (ht.const_mul (A-1))).add_const (G+0))
  have he (t : ℝ) : h.pl (atTime (pole G A) t) =
      (h.L (origin,t))^2-(A-1)*h.L (origin,t)+(G+0) := by
    rw [pl,show zoom (atTime (pole G A) t) = (origin,t) from face rfl rfl rfl]
    simp only [atTime,W.reduced_zero (Nat.succ_pos _),leading,Center.profile,Settings.m,
      Settings.g,Settings.b,one_mul]
  simp only [he]
  exact hd.congr_deriv (by norm_num [tip];ring)

lemma edgeStep0 (G A : ℝ) : h.edgeStep (pole G A) = (1-A)*h.f.U tip := by
  rw [edgeStep,h.edgeTime0,show atTime (pole G A) 0 = pole G A from rfl,leftSlope]
  change divide _ (pole G A,(0:ℝ)-0) = _
  rw [_root_.sub_zero,divide,ite_eq_left rfl,lastD]
  simpa only [leftFrom,zero_add] using (h.at_zero_d G A).deriv

end Pair
end CrossZero.UpperArc.Corner
