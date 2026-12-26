module

public import CrossZero.CuspVariation

@[expose] public section

/-! Parameter differentiation of the horizontal integrand. The two
logarithmic terms have exactly zero derivative. After removal of the
squared speed the derivative extends continuously through both stops. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Cusp
open Horizontal
variable {K : Set BasePoint} {n N : ℕ} {b : Chart K (n+1)} {W : Weight b (N+1)}
  {p : Settings} {x : BasePoint} {c a k θ l r u v y : ℝ}

def P (b : Chart K (n+1)) (c : ℝ) (x : BasePoint) :=
  polynomial x+x.u^2*(x.1.δ*b.pureCorrection c x)

def L (b : Chart K (n+1)) (c : ℝ) (x : BasePoint) :=
  1+x.u^2*(x.1.δ*numeratorCorrection b c x)

lemma P_eq (b : Chart K (n+1)) (c : ℝ) (p : Settings) (u : ℝ) :
    P b c (ray p u) = b.full c p u := by
  change quadratic p u+u^2*(p.δ*_) = _
  rw [Chart.full]
  ring

lemma P_cont (b : Chart K (n+1)) (c : ℝ) : Continuous (P b c) := by
  have h := (pure_c b c).continuous
  unfold P polynomial BasePoint.u Settings.b Settings.g Settings.δ
  fun_prop

lemma L_cont (b : Chart K (n+1)) (c : ℝ) : Continuous (L b c) := by
  have h := (correction_c b c).continuous
  unfold L BasePoint.u Settings.δ
  fun_prop

lemma speed (b : Chart K (n+1)) (c : ℝ) (hs : p.m+u ≠ 0) :
    b.heightSpeed c p u = u*(c^2*b.full c p u) := by
  rw [Chart.heightSpeed,b.pi_full c hs]

lemma full_pos (_hc : 0 < c) (hm : 0 ≤ p.m) (hu : 0 < u)
    (hv : 0 < b.heightSpeed c p u) : 0 < b.full c p u := by
  rw [speed b c (add_pos_of_nonneg_of_pos hm hu).ne'] at hv
  exact pos_of_mul_pos_right (pos_of_mul_pos_right hv hu.le) (sq_nonneg c)

lemma rate_exact (hc : 0 < c) (hm : 0 ≤ p.m) (hu : 0 < u) (hp : 0 < b.full c p u) :
    b.rate c p u = L b c (ray p u)/(u*c^2*b.full c p u) - logRate p u := by
  have hs := (add_pos_of_nonneg_of_pos hm hu).ne'
  have h1 : b.decay (c,ray p u) = 1-(2-p.m/(p.m+u))*b.pi (c,ray p u)+
      c^3*p.δ*u^2*(p.m+u)*decayFactor b.A (c,ray p u) :=
    decay_factor b.A c (ray_physical p u) hs
  rw [Chart.rate,Chart.heightSpeed,h1,b.pi_full c hs]
  simp only [L,numeratorCorrection,ray_u,logRate]
  change _ = (1+u^2*(p.δ*(c^3*(p.m+u)*_)))/(u*c^2*_) - _
  field_simp
  ring

def G (b : Chart K (n+1)) (c θ : ℝ) (x : BasePoint) :=
  x.u*coeffD (numeratorCorrection b c) θ x*P b c x+
    L b c x*(1-x.u*coeffD (b.pureCorrection c) θ x)

lemma G_cont (b : Chart K (n+1)) (c : ℝ) : Continuous (fun z : ℝ × BasePoint => G b c z.1 z.2) :=
  ((continuous_snd.snd.fst.mul (coeffD_cont (correction_c b c))).mul
    ((P_cont b c).comp continuous_snd)).add (((L_cont b c).comp continuous_snd).mul
      (continuous_const.sub (continuous_snd.snd.fst.mul (coeffD_cont (pure_c b c)))))

lemma G_zero (b : Chart K (n+1)) (c : ℝ) (h : x.1.δ = 0) : G b c 0 x = 1 := by
  simp [G,L,coeffD,h]

lemma G_bound (b : Chart K (n+1)) (c : ℝ) (hd : p.δ = 0) :
    ∀ᶠ z : ℝ × Settings in 𝓝 (0,p), ∀ u ∈ Icc (0:ℝ) 1, 0 < z.2.m →
      1/2 < G b c z.1 (ray z.2 u) := by
  have hh : ∀ᶠ z : ℝ × Settings in 𝓝 (0,p),
      ∀ v ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1, 1/2 < G b c z.1 (z.2,v) := by
    apply (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
    intro v _
    have h : ContinuousAt (fun z : (ℝ × Settings) × Plane => (z.1.1,z.1.2,z.2)) ((0,p),v) :=
      by fun_prop
    exact ((G_cont b c).continuousAt.comp h).eventually (lt_mem_nhds
      (show 1/2 < G b c 0 (p,v) by rw [G_zero _ _ hd]; norm_num))
  filter_upwards [hh] with z hz u hu hm
  exact hz _ ⟨hu,ray_bounds hm hu.1⟩

end CrossZero.Cusp
