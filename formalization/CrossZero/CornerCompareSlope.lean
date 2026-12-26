module

public import CrossZero.CornerCompare

@[expose] public section

/-! Both comparison derivatives are one at the corner, including
the common linear/quadratic defect axis. -/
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

lemma viewZ_ref_run (c G A t : ℝ) :
    viewZ c (run (ref G A) t) = (0,Center.profile 1 0 G A,t) := by
  rw [viewZ_run,viewZ_ref];rfl

lemma Z_d (G A : ℝ) : HasDerivAt (along h.Z (ref G A)) 1 0 := by
  have hu := along_d (n := 4) (h.H₂_c G A)
  rw [show time (ref G A) = 0 from rfl] at hu
  have hh := (h.G_d (p := Center.profile 1 0 G A) rfl rfl rfl).sub
    ((h.η_d (p := Center.profile 1 0 G A) rfl rfl rfl).mul
      hu)
  change HasDerivAt (fun t => h.G (0,Center.profile 1 0 G A,t) -
    h.η (0,Center.profile 1 0 G A,t)*along h.H₂ (ref G A) t) _ (0:ℝ) at hh
  rw [show along h.Z (ref G A) = fun t => h.G (0,Center.profile 1 0 G A,t) -
    h.η (0,Center.profile 1 0 G A,t)*along h.H₂ (ref G A) t by
      funext t;rw [along,Z,viewZ_ref_run];rfl]
  exact hh.congr_deriv (by simp only [h.η0 (p := Center.profile 1 0 G A) rfl rfl rfl,zero_mul,add_zero,_root_.sub_zero])

lemma T_d (G A : ℝ) : HasDerivAt (along h.T (ref G A)) 1 0 := by
  have hu := along_d (n := 3) (h.correction_c G A)
  rw [show time (ref G A) = 0 from rfl] at hu
  have hh := (h.Z_d G A).sub
    ((h.input_d (p := Center.profile 1 0 G A) rfl rfl rfl).mul
      hu)
  change HasDerivAt (fun t => along h.Z (ref G A) t -
    h.m (zoom (0,Center.profile 1 0 G A,t))*along h.correction (ref G A) t) _ (0:ℝ) at hh
  rw [show along h.T (ref G A) = fun t => along h.Z (ref G A) t -
    h.m (zoom (0,Center.profile 1 0 G A,t))*along h.correction (ref G A) t by
      funext t;rw [along,T,viewZ_ref_run];rfl]
  exact hh.congr_deriv (by
    rw [show zoom (0,Center.profile 1 0 G A,0) = tip from zoom_pole G A,m,h.e.M_ref]
    ring)

lemma rises (G A : ℝ) : ∀ᶠ q in 𝓝 (ref G A),
    0 < h.J q ∧ 0 < slope h.Z q ∧ 0 < slope h.T q := by
  have hj := (h.J_c G A).continuousAt
  have hz := (slope_c (n := 4) (h.Z_c G A)).continuousAt
  have ht := (slope_c (n := 3) (h.T_c G A)).continuousAt
  exact (hj.eventually (lt_mem_nhds ((h.J0 G A).trans_gt h.U0))).and
    ((hz.eventually (lt_mem_nhds ((h.Z_d G A).deriv.trans_gt one_pos))).and
      (ht.eventually (lt_mem_nhds ((h.T_d G A).deriv.trans_gt one_pos))))

end Pair
end CrossZero.UpperArc.Corner
