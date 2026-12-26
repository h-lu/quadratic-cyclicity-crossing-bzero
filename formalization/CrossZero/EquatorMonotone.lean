module

public import CrossZero.EquatorTrace
public import CrossZero.PeakForm

@[expose] public section

/-! The quotient of the two smooth coefficients decreases uniformly
in reciprocal height, also after absorbing the physical drift. -/
noncomputable section
open Set Filter Topology Real
open scoped ContDiff
namespace CrossZero.UpperArc.Equator
open Horizontal Saddle
variable {a c v M s : ℝ} {K : Set BasePoint} {N : ℕ}
    {b : Chart K (8+1)} {w : Weight b (N+1)} {p : Settings} {x : Family}
variable {z : Zoom}
variable {f : Leg w c v a} {g : Leg w c v (-a)}
open Center
variable {A G α k : ℝ}
open Defect Fiber
variable (f g)
open Peak (atTime adjustTime Inside)
variable {V : Two Triple → ℝ}

abbrev Args := (Data × Plane) × ℝ

def anchor (a G A : ℝ) : Args := (((origin a 1 0 G A,0),0),0)
def point (y : Args) := adjustTime y.1.1 y.2
def weight (y : Args) := linear f g (point y).1 + y.1.2.1 * drift f g (point y)
def ratio (V : Two Triple → ℝ) (y : Args) :=
  (V (point y).1.1 + y.1.2.2 * drift f g (point y))/weight f g y

@[fun_prop] lemma point_c {n : ℕ∞ω} : ContDiff ℝ n point := by
  unfold point adjustTime;fun_prop

lemma weight_c (G A : ℝ) : ContDiffAt ℝ 5 (weight f g) (anchor a G A) :=
  ((linear_c f g G A).comp _ (f := fun y => (point y).1) point_c.contDiffAt.fst).add
    (contDiffAt_fst.snd.fst.mul ((drift_c f g G A).comp _ (f := point) point_c.contDiffAt))

lemma weight_base (G A : ℝ) : weight f g (anchor a G A) = -1 := by
  have ht : Tendsto (fun s : ℝ => origin a 1 s G A) (𝓝[>] 0) (𝓝 (origin a 1 0 G A)) :=
    tendsto_nhdsWithin_of_tendsto_nhds
      (show ContinuousAt (fun s => origin a 1 s G A) 0 by unfold Center.origin basePt;fun_prop)
  have hh := tendsto_nhds_unique_of_eventuallyEq
    ((linear_c f g G A).continuousAt.tendsto.comp ht)
    (tendsto_const_nhds (x := (-1:ℝ))) (linear_face f g G A)
  change linear f g (origin a 1 0 G A)+0*_ = -1
  rw [hh,zero_mul,add_zero]

lemma ratio_c (A : ℝ) (hV : ContDiffAt ℝ 4 V ((basePt 1 0,a),G)) :
    ContDiffAt ℝ 4 (ratio f g V) (anchor a G A) := by
  have hd := (drift_c f g G A).of_le (by norm_num : (4:ℕ∞ω) ≤ 5)
  exact ((hV.comp _ (f := fun y => (point y).1.1) point_c.contDiffAt.fst.fst).add
    (contDiffAt_fst.snd.snd.mul (hd.comp _ (f := point) point_c.contDiffAt))).div
      ((weight_c f g G A).of_le (by norm_num)) (by rw [weight_base];norm_num)

lemma right_deriv {U S : ℝ → ℝ} {d : ℝ} (h : DifferentiableAt ℝ U 0)
    (hd : HasDerivAt S d 0) (he : U =ᶠ[𝓝[>] 0] S) : deriv U 0 = d := by
  have hr := tendsto_nhds_unique_of_eventuallyEq
    (h.continuousAt.continuousWithinAt (s := Ioi 0)).tendsto
    hd.continuousAt.continuousWithinAt.tendsto he
  apply tendsto_nhds_unique_of_eventuallyEq h.hasDerivAt.tendsto_slope_zero_right
    hd.tendsto_slope_zero_right
  filter_upwards [he] with s hs
  simp only [zero_add,hs,hr]

lemma ratio_d (A : ℝ) (hV : ContDiffAt ℝ 4 V ((basePt 1 0,a),G))
    (he : ∀ᶠ x in 𝓝 ((basePt 1 0,a),G), x.1.1 ∈ Sector →
        core f g x = x.1.2*x.2*V x) :
    lastD (ratio f g V) (anchor a G A) < 0 := by
  obtain ⟨S,_,⟨d,hd,hS⟩,hs⟩ := f.toProfile.slope g.toProfile
  have hu := (ratio_c f g A hV).differentiableAt (by norm_num)
  have hv := hu.comp (0:ℝ) (f := fun t => ((anchor a G A).1,t)) (by fun_prop)
  apply lt_of_eq_of_lt _ hd
  apply right_deriv hv hS
  filter_upwards [linear_face f g G A,mixed_face f g hV he,hs] with s hl hm hs'
  change (V ((basePt 1 s,a),G)+0*_)/(linear f g (origin a 1 s G A)+0*_) = S s
  simp only [hm,hl,hs',zero_mul,add_zero,neg_div_neg_eq,div_one]

lemma monotone_near (A : ℝ) (hV : ContDiffAt ℝ 4 V ((basePt 1 0,a),G))
    (he : ∀ᶠ x in 𝓝 ((basePt 1 0,a),G), x.1.1 ∈ Sector →
        core f g x = x.1.2*x.2*V x) :
    ∀ᶠ y in 𝓝 (anchor a G A), weight f g y < 0 ∧ lastD (ratio f g V) y < 0 ∧
      ((point y).1.1.1.1 ∈ Sector →
      (point y).2 = (point y).1.2*y.1.2.1+coef (point y).1*y.1.2.2 →
        central f g (point y) = weight f g y*((point y).1.2+coef (point y).1*ratio f g V y)) := by
  have hw : weight f g (anchor a G A) < 0 := by rw [weight_base];norm_num
  have hd := (lastD_smooth (n := 3) (ratio_c f g A hV)).continuousAt
  filter_upwards [(weight_c f g G A).continuousAt.eventually (gt_mem_nhds hw),
    hd.eventually (gt_mem_nhds (ratio_d f g A hV he)),
    (point_c (n := 1)).continuous.continuousAt.eventually (expand f g A he)] with y hy ht hx
  refine ⟨hy,ht,?_⟩
  intro h hδ
  rw [hx h,hδ,ratio,mul_add,mul_left_comm (weight f g y) (coef _),
    mul_div_cancel₀ _ hy.ne]
  unfold weight
  ring

end CrossZero.UpperArc.Equator
