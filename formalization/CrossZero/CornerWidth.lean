module

public import CrossZero.CornerSignRule

@[expose] public section

/-! The time weight and attenuation have a common smooth factor
equal to the signed distance from the moving root. -/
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

def width (z : Zoom) := z.2.2-h.edgeTime z
def rateM (x : Family) := x.2*h.e.j h.r.g x
def rateη (x : Family) := h.rateM x*lastD h.d.E x

@[simp] lemma rateM0 : h.rateM tip = 0 := zero_mul _
@[simp] lemma rateη0 : h.rateη tip = 0 := by rw [rateη,rateM0,zero_mul]

lemma rateM_c : ContDiffAt ℝ 18 h.rateM tip := contDiffAt_snd.mul (h.e.j_c _)
lemma rateη_c : ContDiffAt ℝ 15 h.rateη tip :=
  (h.rateM_c.of_le (by norm_num)).mul (lastD_smooth (n := 15) h.d.smooth.contDiffAt)

lemma width_pos (hv : h.allowed z) : 0 < h.width z :=
  sub_pos.mpr ((le_max_right ..).trans_lt hv.2.2)

lemma m_eq (z : Zoom) : h.m (zoom z) = h.width z*h.rateM (zoom z) := by
  simp only [m,End.M,width,edgeTime,rateM,show (zoom z).2 = z.2.2 from rfl];ring

lemma η_eq (G A : ℝ) : ∀ᶠ q in 𝓝 (ref G A),
    h.η (viewZ c q) = h.width (viewZ c q)*h.rateη (zoom (viewZ c q)) := by
  filter_upwards [(view_t c G A).eventually h.d.law] with q he
  change h.m (zoom (viewZ c q))*lastD h.d.E (zoom (viewZ c q)) = h.η (viewZ c q) at he
  rw [← he,h.m_eq,rateη,mul_assoc]

def unitZ (q : Signal) := h.V (zoom (viewZ c q)) - h.rateη (zoom (viewZ c q))*h.H₂ q
def unitT (q : Signal) := h.unitZ q - h.rateM (zoom (viewZ c q))*h.correction q

@[simp] lemma unitZ0 (G A : ℝ) : h.unitZ (ref G A) = 1 := by simp [unitZ]
@[simp] lemma unitT0 (G A : ℝ) : h.unitT (ref G A) = 1 := by simp [unitT]
lemma unitZ_c (G A : ℝ) : ContinuousAt h.unitZ (ref G A) :=
  (pullF h.V_c c G A).continuousAt.sub
    ((pullF h.rateη_c c G A).continuousAt.mul (h.H₂_c G A).continuousAt)
lemma unitT_c (G A : ℝ) : ContinuousAt h.unitT (ref G A) :=
  (h.unitZ_c G A).sub ((pullF h.rateM_c c G A).continuousAt.mul
    (h.correction_c G A).continuousAt)

def loss (z : Zoom) := scaleD c z*h.E (zoom z)

lemma loss0 (G A : ℝ) : h.loss (pole G A) = 0 := by simp [loss,scaleD,pole]
lemma weighted (G A : ℝ) : ∀ᶠ q in 𝓝 (ref G A),
    h.Z q = h.width (viewZ c q)*h.unitZ q - h.pl (viewZ c q)*h.loss (viewZ c q) ∧
    h.T q = h.width (viewZ c q)*h.unitT q - h.pl (viewZ c q)*h.loss (viewZ c q) := by
  filter_upwards [h.η_eq G A] with q hh
  have he : h.lrate (zoom (viewZ c q)) = h.width (viewZ c q)*h.V (zoom (viewZ c q)) := rfl
  constructor <;> simp only [T,Z,Pair.G,unitT,unitZ,loss,h.m_eq,he,hh] <;> ring

end Pair
end CrossZero.UpperArc.Corner
