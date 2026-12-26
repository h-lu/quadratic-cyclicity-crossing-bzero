module

public import CrossZero.PeakHeight

@[expose] public section

/-! The two invariant graphs on the moving saddle. Here the
linear fast equation gives exact straight lines on the zero face. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Peak
open Horizontal Saddle
variable {a c s : ℝ}

def pos (a : ℝ) := (Real.sqrt (a^2+4)+a)/2

lemma pos_pos (a : ℝ) : 0 < pos a := by
  have hh := (Real.lt_sqrt (abs_nonneg a) (y := a^2+4)).mpr (by rw [sq_abs];linarith)
  unfold pos
  linarith [neg_le_abs a]

lemma pos_eq (a : ℝ) : (pos a)^2 = 1+a*pos a := by
  unfold pos
  nlinarith [Real.sq_sqrt (show 0 ≤ a^2+4 by positivity)]

lemma gap_eq (a : ℝ) : pos a - pos (-a) = a := by
  rw [pos,pos,neg_sq];ring

lemma mul_eq (a : ℝ) : pos a * pos (-a) = 1 := by
  nlinarith [pos_eq a,congrArg (pos a * ·) (gap_eq a)]

namespace Cap
variable (e : Cap c a)

def lift (z : Settings × ℝ × ℝ) :=
  e.H (z.1,z.2.1)+e.A (z.1,z.2.1)*z.2.2+e.C (z.1,z.2.1)*z.2.1*z.2.2^2

@[simp] lemma lift_ref (y m : ℝ) : e.lift (ref a,y,m) = 1+a*m := by simp [lift]

lemma lift_c (s : ℝ) : ContDiffAt ℝ 16 e.lift (ref a,0,s) := by
  let V := fun z : Settings × ℝ × ℝ => (z.1,z.2.1)
  have hv : ContDiffAt ℝ 16 V (ref a,0,s) := by unfold V;fun_prop
  have h := (e.smooth_all.1.comp _ (f := V) hv)
  have h' := e.smooth_all.2.1.comp _ (f := V) hv
  have h'' := e.smooth_all.2.2.comp _ (f := V) hv
  exact (h.add (h'.mul contDiffAt_snd.snd)).add ((h''.mul contDiffAt_snd.fst).mul
    (contDiffAt_snd.snd.pow 2))

lemma lift_derivative (hn : s ≠ 0) :
    HasDerivAt (fun m => e.lift (ref a,0,m)/m) (-(1/s^2)) s := by
  simp only [lift_ref]
  apply ((((hasDerivAt_id' s).const_mul a).const_add 1).div (hasDerivAt_id' s) hn).congr_deriv
  ring

structure Branch (s : ℝ) (f : Family → ℝ) : Prop where
  zero : ∀ p, f (p,0) = 0
  slope : lastD f (ref a,0) = s
  smooth : ContDiffAt ℝ 16 f (ref a,0)
  line : ∀ᶠ t in 𝓝 (0:ℝ), f (ref a,t) = t*s
  invariant : ∀ᶠ x in 𝓝 (ref a,(0:ℝ)), lastD f x * f x = e.acc x.1 x.2 (f x)

theorem branch (hs : s^2 = 1+a*s) : ∃ f, e.Branch s f := by
  have hn : s ≠ 0 := by intro h;simp [h] at hs
  obtain ⟨f,hf,hd,hc,hl,hi⟩ := moving_graph (n := 16) (p := ref a) (s := s)
    (x := fun _ => 0) (y := fun _ => 0) (X := fun _ _ v => v) (Y := e.acc)
    (U := fun z => z.2.2) (V := e.lift) (a := 1/s^2) (by decide)
    contDiffAt_const contDiffAt_const (by positivity) contDiffAt_snd.snd (e.lift_c s)
    hn (by simp [← sq,hs]) (e.lift_derivative hn) (Eventually.of_forall fun p u m => by
      simp only [zero_add,acc,lift]
      exact ⟨trivial,by ring⟩)
  refine ⟨f,hf,hd,hc,?_,hi⟩
  have ht : Tendsto (fun y : ℝ => (ref a,y)) (𝓝 0) (𝓝 (ref a,0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [ht.eventually hl] with y h
  simpa using h (fun w => by simp [← sq,hs])

end Cap
end CrossZero.UpperArc.Peak
