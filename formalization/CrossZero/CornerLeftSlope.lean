module

public import CrossZero.CornerSignBound

@[expose] public section

/-! The left section is divided first at zero and then at the
signed moving boundary. Each quotient extends smoothly. -/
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

def leftFrom (e : Zoom → ℝ) (x : Zoom × ℝ) := h.pl (atTime x.1 (e x.1+x.2))
def leftSlope (e : Zoom → ℝ) (z : Zoom) := divide (h.leftFrom e) (z,z.2.2-e z)

lemma secant (e : Zoom → ℝ) (z : Zoom) :
    h.pl z = h.pl (atTime z (e z)) + (z.2.2-e z)*h.leftSlope e z := by
  have ht := divide_mul (h.leftFrom e) (z,z.2.2-e z)
  simp only [leftFrom,add_zero] at ht
  have hs : e z + (z.2.2-e z) = z.2.2 := by ring
  simp only [hs,show atTime z z.2.2 = z from rfl] at ht
  exact (eq_add_of_sub_eq' ht.symm)

lemma leftSlope_c {e : Zoom → ℝ} (hc : ContDiffAt ℝ 8 e (pole G₀ A₀))
    (he : e (pole G₀ A₀) = 0) :
    ContDiffAt ℝ 7 (h.leftSlope e) (pole G₀ A₀) := by
  let f := fun x : Zoom × ℝ => atTime x.1 (e x.1+x.2)
  have hd : ContDiffAt ℝ 8 f (pole G₀ A₀,0) :=
    Peak.atTime_c.contDiffAt.comp _ (f := fun x : Zoom × ℝ => (x.1,e x.1+x.2))
      (contDiffAt_fst.prodMk ((hc.comp (pole G₀ A₀,0) (f := @Prod.fst Zoom ℝ)
        contDiffAt_fst).add contDiffAt_snd))
  have hp : ContDiffAt ℝ 8 h.pl (pole G₀ A₀) := h.pl_c rfl rfl rfl
  have hf : f (pole G₀ A₀,0) = pole G₀ A₀ := by simp only [f,he,zero_add];rfl
  rw [← hf] at hp
  have hh := divide_smooth_zero (n := 6) (p := pole G₀ A₀) (f := h.leftFrom e) (hp.comp _ hd)
  have hq : (pole G₀ A₀,(pole G₀ A₀).2.2-e (pole G₀ A₀)) = (pole G₀ A₀,(0:ℝ)) := by
    rw [he,_root_.sub_zero]
  rw [← hq] at hh
  exact hh.comp _ (f := fun z => (z,z.2.2-e z))
    (contDiffAt_id.prodMk (contDiffAt_snd.snd.sub (hc.of_le (by norm_num))))

@[simp] lemma edgeTime0 (G A : ℝ) : h.edgeTime (pole G A) = 0 := by
  rw [edgeTime,zoom_pole];exact h.e.ref
lemma edgeTime_c (G A : ℝ) : ContDiffAt ℝ 19 h.edgeTime (pole G A) := by
  have ht := h.e.smooth
  rw [show origin = (zoom (pole G A)).1 by rw [zoom_pole]] at ht
  exact ht.comp _ (f := fun z => (zoom z).1) zoom_c.fst.contDiffAt
lemma edgeSlope_c (G A : ℝ) : ContDiffAt ℝ 7 (h.leftSlope h.edgeTime) (pole G A) :=
  h.leftSlope_c ((h.edgeTime_c G A).of_le (by norm_num)) (h.edgeTime0 G A)

lemma from_edge (z : Zoom) :
    h.pl z = h.edgeValue z + h.width z*h.leftSlope h.edgeTime z := h.secant h.edgeTime z

end Pair
end CrossZero.UpperArc.Corner
