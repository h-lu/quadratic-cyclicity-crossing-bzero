module

public import CrossZero.CuspDensity

@[expose] public section

/-! Derivative at a fixed abscissa on the physical surface. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Cusp
open Horizontal
variable {K : Set BasePoint} {n N : ℕ} {b : Chart K (n+1)} {W : Weight b (N+1)}
  {p : Settings} {x : BasePoint} {c a k θ l r u v y : ℝ}

variable {t : ℝ}

lemma full_cont (b : Chart K (n+1)) (c θ : ℝ) (hm : 0 < p.m) (hu : 0 < u) :
    ContinuousAt (fun z : Plane => b.full c (shift p θ z.1) z.2) (t,u) := by
  simp only [← P_eq,ray,shift_m]
  apply (P_cont b c).continuousAt.comp (x := (t,u))
    (f := fun z : Plane => (shift p θ z.1,z.2,p.m/(p.m+z.2)))
  unfold shift
  fun_prop (disch := exact (add_pos hm hu).ne')

def changeRate (b : Chart K (n+1)) (c θ : ℝ) (p : Settings) (u : ℝ) :=
  G b c θ (ray p u)/(c^2*(b.full c p u)^2)

lemma change_cont (hc : 0 < c) (hm : 0 < p.m) (hu : 0 < u)
    (h : 0 < b.full c (shift p θ t) u) :
    ContinuousAt (fun z : Plane => changeRate b c θ (shift p θ z.1) z.2) (t,u) := by
  have hi : ContinuousAt (fun z : Plane => (θ,ray (shift p θ z.1) z.2)) (t,u) := by
    simp only [ray,shift_m]
    unfold shift
    fun_prop (disch := exact (add_pos hm hu).ne')
  exact ((G_cont b c).continuousAt.comp hi).div
    (continuousAt_const.mul ((full_cont b c θ hm hu).pow 2))
    (mul_ne_zero (pow_ne_zero 2 hc.ne') (pow_ne_zero 2 h.ne'))

lemma rate_cont (hc : 0 < c) (hm : 0 < p.m) (hu : 0 < u)
    (h : 0 < b.full c (shift p θ t) u) :
    ContinuousAt (fun z : Plane => b.rate c (shift p θ z.1) z.2) (t,u) := by
  have hi : ContinuousAt (fun z : Plane => (c,ray (shift p θ z.1) z.2)) (t,u) := by
    simp only [ray,shift_m]
    unfold shift
    fun_prop (disch := exact (add_pos hm hu).ne')
  have hf := b.decay_c.continuous.continuousAt.comp hi
  have hg := b.pi_c.continuous.continuousAt.comp hi
  have h₁ : 0 < b.heightSpeed c (shift p θ t) u := by
    rw [speed b c (by rw [shift_m]; exact (add_pos hm hu).ne')]
    positivity
  exact hf.div (continuousAt_snd.mul hg) h₁.ne'

lemma full_deriv (b : Chart K (n+1)) (c θ t u : ℝ) (p : Settings) :
    HasDerivAt (fun s => b.full c (shift p θ s) u)
      (-u+u^2*coeffD (b.pureCorrection c) θ (ray (shift p θ t) u)) t := by
  have hd : HasDerivAt (fun s => quadratic (shift p θ s) u) (-u) t := by
    simp only [quadratic,shift_g,shift_b]
    simpa only [one_mul] using
      ((((hasDerivAt_id' t).const_add p.b).mul_const u).const_sub (u^2)).add_const p.g
  refine (hd.add ((coeffD_law (pure_c b c) p θ t u).const_mul (u^2))).congr_of_eventuallyEq ?_
  filter_upwards with s
  simp only [Chart.full,Pi.add_apply]
  ring

lemma L_deriv (b : Chart K (n+1)) (c θ t u : ℝ) (p : Settings) :
    HasDerivAt (fun s => L b c (ray (shift p θ s) u))
      (u^2*coeffD (numeratorCorrection b c) θ (ray (shift p θ t) u)) t :=
  ((coeffD_law (correction_c b c) p θ t u).const_mul (u^2)).const_add 1

lemma rate_deriv (hc : 0 < c) (hm : 0 < p.m) (hu : 0 < u)
    (h : 0 < b.full c (shift p θ t) u) :
    HasDerivAt (fun s => b.rate c (shift p θ s) u)
      (changeRate b c θ (shift p θ t) u) t := by
  have hh := full_deriv b c θ t u p
  have hd := ((L_deriv b c θ t u p).div (hh.const_mul (u*c^2))
    (mul_ne_zero (by positivity) h.ne')).sub_const (logRate p u)
  refine (hd.congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [changeRate,G,ray_u,P_eq]
    field_simp
    ring
  filter_upwards [hh.continuousAt.eventually (lt_mem_nhds h)] with s hs
  rw [rate_exact hc (by rw [shift_m];exact hm.le) hu hs,logRate,logRate,shift_m]
  rfl

end CrossZero.Cusp
