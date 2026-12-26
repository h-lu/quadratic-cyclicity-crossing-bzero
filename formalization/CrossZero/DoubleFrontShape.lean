module

public import CrossZero.DoubleCenter

@[expose] public section

/-! At the double root the angular speed and its derivative both
vanish. The sign of the adjusted comparison slope therefore comes
from the transverse derivative of the landing alone. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Double
open Horizontal Fiber Equator Pole
open Saddle hiding ref tip
variable {a c l u s t v β κ : ℝ} {p : Settings} {z : Plane} {x : Family}

variable {K : Set BasePoint} {b : Chart K (8+1)}
  {N : ℕ} {w : Weight b (N+1)} {U V m r e : ℝ} {g : Sector c κ} {d : g.Timing}
open Real
variable {f : Leg w c v 2}
open Center
namespace Sector.Landing
variable (h : g.Landing b U v) (d) (f) (hc : 0 < c) (hU : g.Extent U)

def score (h : g.Landing b U v) (d : g.Timing) (f : Leg w c v 2) (hc : 0 < c) (hU : g.Extent U) (x : Data) := (h.patch d hc hU).numerator f (position c 0 x)

lemma score_c (hr : Station w c v (-2) 1) (G A : ℝ) :
    ContDiffAt ℝ 6 (h.score d f hc hU) (originD 0 G A) := by
  have hf := (h.patch d hc hU).numerator_c (p := profile 2 1 G A) f hr rfl rfl rfl
  have hh : position c 0 (originD 0 G A) = (0,profile 2 1 G A,0) := by simp
  rw [← hh] at hf
  exact (hf.of_le (by norm_num)).comp _ (f := position c 0) (position_c c 0 G A 6)

lemma off_face (G A : ℝ) (hy : 1-t ∈ Icc 1 (high κ)) :
    h.score d f hc hU (originD t G A) =
      (h.rate (hub t) - (h.R (hub t)-1)^2) + G*(h.rate (hub t)-1) + A*(-h.R (hub t)) := by
  have hz : (h.patch d hc hU).tag (hub t) = 0 := by
    change U*g.B (baseP,1-t) = 0
    rw [g.toFactor.shut hy,mul_zero]
  rw [score,position0,zero_add,Patch.numerator_face _ _ rfl rfl rfl hz]
  change h.rate (hub t)*(G+1) - ((1*h.R (hub t))^2+(A-2)*(1*h.R (hub t))+(G+1)) = _
  ring

lemma rate0 : h.rate mark = 0 := by rw [rate,clock0,zero_mul]
lemma rate_d : HasDerivAt (fun t => h.rate (hub t)) 0 0 := by
  have hd := (lastD_eq (n := 9) (clock_c (c := c))).mul (lastD_eq (n := 8) h.rate_c)
  rw [clock_d,clock0,zero_mul,zero_mul,add_zero] at hd
  exact hd

lemma at_origin (G A : ℝ) :
    h.score d f hc hU (originD 0 G A) = G*(-1)+A*(-1) := by
  have he := h.off_face d f hc hU G A
    (t := 0) (by rw [_root_.sub_zero];exact left_mem_Icc.mpr g.toFactor.high_gt.le)
  rw [show hub 0 = mark from rfl,h.rate0,h.value] at he
  linarith

def slope (t : ℝ) := (h.rate (hub t)-1)/(-h.R (hub t))

lemma slope_d : HasDerivAt h.slope (-lastD h.R mark) 0 := by
  have he : HasDerivAt (fun t => h.R (hub t)) (lastD h.R mark) 0 := lastD_eq (n := 9) h.smooth
  have hh := (h.rate_d.sub_const 1).div he.neg (by
    change -h.R mark ≠ 0;rw [h.value];norm_num)
  refine hh.congr_deriv ?_
  simp only [Pi.neg_apply,show hub 0 = mark from rfl,h.rate0,h.value]
  ring

def shape (hr : Station w c v (-2) 1) : Shape (h.score d f hc hU) where
  m := -1
  n := -1
  negative := by norm_num
  affine := ⟨h.score_c d f hc hU hr,h.at_origin d f hc hU⟩
  side := -1
  sign := by norm_num
  slope := h.slope
  drop := -lastD h.R mark
  dec := neg_neg_of_pos h.positive
  deriv := h.slope_d
  face := by
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr g.toFactor.high_gt)] with t ht
    refine ⟨-h.R (hub (-1*t)),h.rate (hub (-1*t))-1,
      h.rate (hub (-1*t))-(h.R (hub (-1*t))-1)^2,rfl,fun G A =>
        h.off_face d f hc hU G A ?_⟩
    constructor <;> linarith [ht.1,ht.2]

end Sector.Landing
end CrossZero.UpperArc.Double
