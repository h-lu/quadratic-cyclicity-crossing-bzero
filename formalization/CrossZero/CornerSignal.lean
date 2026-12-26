module

public import CrossZero.CornerFactors

@[expose] public section

/-! Calculus in the original variable, with the parameters and
the division coefficients held fixed. -/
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

def time (q : Signal) := q.2.1.1.1.1.2
def run (q : Signal) (t : ℝ) : Signal := (q.1,adjustTime q.2 t)
def along (R : Signal → ℝ) (q : Signal) (t : ℝ) := R (run q t)
def slope (R : Signal → ℝ) (q : Signal) := deriv (along R q) (time q)
def viewZ (c : ℝ) (q : Signal) := chartZ c q.2

@[simp] lemma time_run (q : Signal) (t : ℝ) : time (run q t) = t := rfl
@[simp] lemma run_time (q : Signal) : run q (time q) = q := rfl
@[simp] lemma run_run (q : Signal) (s t : ℝ) : run (run q t) s = run q s := rfl
@[simp] lemma along_time (R : Signal → ℝ) (q : Signal) : along R q (time q) = R q := rfl
@[simp] lemma viewZ_run (c : ℝ) (q : Signal) (t : ℝ) :
    viewZ c (run q t) = atTime (viewZ c q) t := rfl
@[simp] lemma viewZ_ref (c G A : ℝ) : viewZ c (ref G A) = pole G A := seed_Z c G A
@[simp] lemma viewZ_time (c : ℝ) (q : Signal) : (viewZ c q).2.2 = time q := rfl

@[fun_prop] lemma time_c {n : ℕ∞ω} : ContDiff ℝ n time := by unfold time;fun_prop
@[fun_prop] lemma run_c {n : ℕ∞ω} : ContDiff ℝ n (fun x : Signal × ℝ => run x.1 x.2) :=
  contDiff_fst.fst.prodMk (Peak.adjustTime_c.comp (contDiff_fst.snd.prodMk contDiff_snd))
@[fun_prop] lemma run_q {n : ℕ∞ω} (q : Signal) : ContDiff ℝ n (run q) :=
  run_c.comp (contDiff_const.prodMk contDiff_id)
lemma viewZ_c (c G A : ℝ) (n : ℕ) : ContDiffAt ℝ n (viewZ c) (ref G A) :=
  (seed_c c G A n).comp _ (f := @Prod.snd Mix Data) contDiffAt_snd

lemma along_c {n : ℕ∞ω} (hr : ContDiffAt ℝ n R q) :
    ContDiffAt ℝ n (along R q) (time q) :=
  hr.comp (time q) (f := run q) (run_q q).contDiffAt

lemma along_d (hr : ContDiffAt ℝ (n+1 : ℕ) R q) :
    HasDerivAt (along R q) (slope R q) (time q) :=
  ((along_c hr).differentiableAt (by simp)).hasDerivAt

lemma slope_c (hr : ContDiffAt ℝ (n+1 : ℕ) R q) :
    ContDiffAt ℝ n (slope R) q := by
  have hh := hr.comp (q,time q) (f := fun x : Signal × ℝ => run x.1 x.2) run_c.contDiffAt
  have hs := lastD_smooth (n := n) hh
  exact hs.comp q (f := fun q => (q,time q)) (contDiffAt_id.prodMk time_c.contDiffAt)

lemma viewZ_t (c G A : ℝ) : Tendsto (viewZ c) (𝓝 (ref G A)) (𝓝 (pole G A)) :=
  (seed_t c G A).comp continuousAt_snd.tendsto

lemma view_t (c G A : ℝ) : Tendsto (zoom ∘ viewZ c) (𝓝 (ref G A)) (𝓝 tip) :=
  (seed_f c G A).comp continuousAt_snd.tendsto

end Pair
end CrossZero.UpperArc.Corner
