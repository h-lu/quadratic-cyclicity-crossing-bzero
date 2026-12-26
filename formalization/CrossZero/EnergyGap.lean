module

public import CrossZero.EnergyOrder
public import CrossZero.SmoothSlope

@[expose] public section

/-! Smooth division of the difference of the two limiting feet.
The divided difference satisfies a forced linear equation even
at a=0. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc
open Fiber Saddle
variable {a k e : ℝ}

def gapData (x : Plane × ℝ) :=
  atEnergy (-x.2) x.1.1 x.1.2 - atEnergy x.2 x.1.1 x.1.2

def gap (a k e : ℝ) := divide gapData ((k,e),a)

lemma gap_eq (a k e : ℝ) : a*gap a k e = atEnergy (-a) k e - atEnergy a k e := by
  simpa only [gap,gapData,neg_zero,sub_self,_root_.sub_zero] using divide_mul gapData ((k,e),a)

lemma gapData_c (a k : ℝ) (he : 0 < e) (n : ℕ) :
    ContDiffAt ℝ (n+1:ℕ) gapData ((k,e),a) :=
  ((energy_smooth (-a) k he n).comp ((k,e),a) (f := fun x : Plane × ℝ => ((-x.2,x.1.1),x.1.2))
    ((contDiffAt_snd.neg.prodMk contDiffAt_fst.fst).prodMk contDiffAt_fst.snd)).sub
  ((energy_smooth a k he n).comp ((k,e),a) (f := fun x : Plane × ℝ => ((x.2,x.1.1),x.1.2))
    ((contDiffAt_snd.prodMk contDiffAt_fst.fst).prodMk contDiffAt_fst.snd))

def gapMap (x : Plane × ℝ) := gap x.1.1 x.1.2 x.2

lemma gap_c (a k : ℝ) (he : 0 < e) (n : ℕ) :
    ContDiffAt ℝ (n+1:ℕ) gapMap ((a,k),e) :=
  (divide_smooth (n := n) (gapData_c a k he (n+1)) (gapData_c 0 k he (n+1))).comp
    ((a,k),e) (f := fun x : Plane × ℝ => ((x.1.2,x.2),x.1.1))
    ((contDiffAt_fst.snd.prodMk contDiffAt_snd).prodMk contDiffAt_fst.fst)

lemma gap_deriv (a k : ℝ) (he : 0 < e) :
    HasDerivAt (gap a k) (lastD gapMap ((a,k),e)) e := lastD_eq (gap_c a k he 0)

def gapRate (k r l g : ℝ) := r^2+l^2-(r^2+r*l+l^2+k)*g

lemma gap_law (ha : a ≠ 0) (k : ℝ) (he : 0 < e) :
    lastD gapMap ((a,k),e) = gapRate k (atEnergy (-a) k e) (atEnergy a k e) (gap a k e) := by
  have hd := (gap_deriv a k he).const_mul a
  have hh := (energy_ode (-a) k he).sub (energy_ode a k he)
  have h₁ := hd.unique (hh.congr_of_eventuallyEq (Eventually.of_forall (gap_eq a k)))
  apply mul_left_cancel₀ ha
  rw [h₁]
  unfold gapRate cubic
  linear_combination (atEnergy (-a) k e ^ 2 + atEnergy (-a) k e * atEnergy a k e +
    atEnergy a k e ^ 2 + k)*gap_eq a k e

lemma gap_ode (a k : ℝ) (he : 0 < e) :
    HasDerivAt (gap a k) (gapRate k (atEnergy (-a) k e) (atEnergy a k e) (gap a k e)) e := by
  refine (gap_deriv a k he).congr_deriv ?_
  have hi : ContinuousAt (fun t : ℝ => ((t,k),e)) a := by fun_prop
  have hj : ContinuousAt (fun t : ℝ => ((-t,k),e)) a := by fun_prop
  have h₁ := (lastD_smooth (gap_c a k he 0)).continuousAt.comp
    (f := fun t : ℝ => ((t,k),e)) hi
  have h₂ := (energy_smooth (-a) k he 0).continuousAt.comp (f := fun t : ℝ => ((-t,k),e)) hj
  have h₃ := (energy_smooth a k he 0).continuousAt.comp (f := fun t : ℝ => ((t,k),e)) hi
  have h₄ := (gap_c a k he 0).continuousAt.comp (f := fun t : ℝ => ((t,k),e)) hi
  have hc : ContinuousAt (fun t => gapRate k (atEnergy (-t) k e) (atEnergy t k e) (gap t k e)) a :=
    ((h₂.pow 2).add (h₃.pow 2)).sub
      (((((h₂.pow 2).add (h₂.mul h₃)).add (h₃.pow 2)).add continuousAt_const).mul h₄)
  by_cases ha : a = 0
  · subst a
    have ht : Tendsto (fun t : ℝ => lastD gapMap ((t,k),e)) (𝓝[>] 0) (𝓝 (lastD gapMap ((0,k),e))) :=
      h₁.tendsto.mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique_of_eventuallyEq ht (hc.tendsto.mono_left nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with t ht;exact gap_law (ne_of_gt ht) k he)
  exact gap_law ha k he

end CrossZero.UpperArc
