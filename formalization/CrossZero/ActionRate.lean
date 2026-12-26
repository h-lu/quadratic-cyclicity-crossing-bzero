module

public import CrossZero.ReciprocalLimit

@[expose] public section

/-! The horizontal exponent splits into the action of a pure
quadratic, two elementary logarithms, and a term proportional
to the drift. We will estimate the latter without differentiating
an integral at its singular lower endpoint. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Horizontal
variable {n : ℕ} {K : Set BasePoint} {c m r u l : ℝ} {p : Settings}

def quadratic (p : Settings) (u : ℝ) := u^2-p.b*u+p.g
def pureRate (r : ℝ) (p : Settings) (u : ℝ) := r^2/(u*quadratic p u)
def logRate (p : Settings) (u : ℝ) := 1/u+1/(p.m+u)

lemma action_algebra {C D X δ : ℝ} (hc : 0 < c) (hu : 0 < u)
    (hs : m+u ≠ 0) (hx : X ≠ 0) (ha : X+c*δ*u^2*(m+u)*C ≠ 0) :
    let P := X+c*δ*u^2*(m+u)*C
    let π := c^2*P
    let Λ := 1-(2-m/(m+u))*π+c^3*δ*u^2*(m+u)*D
    (c*r)^2*(Λ/(u*π)) + (c*r)^2*(1/u+1/(m+u)) - r^2/(u*X)
      = δ*(r^2/P)*(u*(m+u)/X)*(c^3*D*X-c*C) := by
  dsimp only
  generalize h : X+c*δ*u^2*(m+u)*C = P at ha ⊢
  field_simp
  rw [← h]
  ring

namespace Chart
variable (b : Chart K n)

def pureCorrection (c : ℝ) (y : BasePoint) :=
  c*(y.1.m+y.u)*piFactor b.A (c,y)

def driftCorrection (c : ℝ) (y : BasePoint) :=
  c^3*decayFactor b.A (c,y)*polynomial y-c*piFactor b.A (c,y)

def full (c : ℝ) (p : Settings) (u : ℝ) :=
  quadratic p u + p.δ*u^2*b.pureCorrection c (ray p u)

lemma correction_bound (hK : IsCompact K) (c : ℝ) : ∃ C > 0, ∀ y ∈ K,
    |b.pureCorrection c y| ≤ C ∧ |b.driftCorrection c y| ≤ C := by
  have hc : Continuous (fun y : BasePoint => (c,y)) := continuous_const.prodMk continuous_id
  have hi := (piFactor_c b.coefficients.smooth).continuous.comp hc
  have hj := (decayFactor_c b.coefficients.smooth).continuous.comp hc
  have ht : Continuous (b.pureCorrection c) := by
    unfold pureCorrection BasePoint.u Settings.m
    fun_prop
  have hk : Continuous (b.driftCorrection c) := by
    unfold driftCorrection polynomial BasePoint.u Settings.b Settings.g
    fun_prop
  obtain ⟨a,ha⟩ := hK.exists_bound_of_continuousOn ht.continuousOn
  obtain ⟨d,hd⟩ := hK.exists_bound_of_continuousOn hk.continuousOn
  refine ⟨max 1 (max a d),by positivity,fun y hy => ?_⟩
  simp only [Real.norm_eq_abs] at ha hd
  exact ⟨(ha _ hy).trans ((le_max_left _ _).trans (le_max_right _ _)),
    (hd _ hy).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

lemma pi_full (c : ℝ) (hs : p.m+u ≠ 0) :
    b.pi (c,ray p u) = c^2*b.full c p u := by
  rw [pi,pi_factor b.A c (ray_physical p u) hs]
  simp only [full,pureCorrection,quadratic,polynomial,ray_u]
  change c^2*(u^2-p.b*u+p.g+c*p.δ*u^2*(p.m+u)*_) = c^2*(u^2-p.b*u+p.g+p.δ*u^2*(c*(p.m+u)*_))
  ring

lemma rate_split (hc : 0 < c) (hu : 0 < u) (hs : p.m+u ≠ 0)
    (hp : 0 < quadratic p u) (ha : 0 < b.full c p u) (r : ℝ) :
    (c*r)^2*b.rate c p u + (c*r)^2*logRate p u - pureRate r p u =
      p.δ*(r^2/b.full c p u)*(u*(p.m+u)/quadratic p u)*b.driftCorrection c (ray p u) := by
  have h0 : b.full c p u = quadratic p u+c*p.δ*u^2*(p.m+u)*piFactor b.A (c,ray p u) := by
    change quadratic p u+p.δ*u^2*(c*(p.m+u)*_) = _
    ring
  have h1 : b.decay (c,ray p u) = 1-(2-p.m/(p.m+u))*b.pi (c,ray p u)+
      c^3*p.δ*u^2*(p.m+u)*decayFactor b.A (c,ray p u) :=
    decay_factor b.A c (ray_physical p u) hs
  rw [rate,heightSpeed,h1,b.pi_full c hs,h0]
  exact action_algebra (D := decayFactor b.A (c,ray p u)) hc hu hs hp.ne' (h0 ▸ ha.ne')

end Chart
end CrossZero.Horizontal
