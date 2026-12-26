module

public import CrossZero.SaddleGraph

@[expose] public section

/-! The two invariant curves at the left saddle of the actual field. -/
noncomputable section
open Filter Set Topology
open scoped ContDiff
namespace CrossZero.Saddle
open Power.Negative

def slope (d : ℝ) := ((1+d) * rad d)⁻¹

variable {d : ℝ}

structure Curves (d : ℝ) extends Point d where
  f : Params × ℝ → ℝ
  g : Params × ℝ → ℝ
  fe : ∀ p, f (p,v p) = x p
  ge : ∀ p, g (p,x p) = v p
  fc : ContDiffAt ℝ 12 f (ref d,0)
  gc : ContDiffAt ℝ 12 g (ref d,-rad d)
  fd : lastD f (ref d,0) = slope d
  gd : lastD g (ref d,-rad d) = 0
  stable : ∀ᶠ z in 𝓝 (ref d,(0:ℝ)), lastD f z * Y z.1 (f z) z.2 = X z.1 (f z) z.2
  unstable : ∀ᶠ z in 𝓝 (ref d,-rad d), lastD g z * X z.1 z.2 (g z) = Y z.1 z.2 (g z)
  exact_line : ∀ᶠ z in 𝓝 (ref d,-rad d), z.1.δ = 0 → g z = 0

namespace Point
variable (e : Point d)

def Us (z : Params × ℝ × ℝ) := e.v z.1*z.2.2 + e.x z.1 + z.2.1*z.2.2
def Vs (z : Params × ℝ × ℝ) := e.A z.1*z.2.2 + e.C z.1 +
    z.2.1*(z.1.B*z.2.2^2 + z.1.α*z.2.2 - z.1.k)
def Uu (z : Params × ℝ × ℝ) := e.A z.1 + e.C z.1*z.2.2 +
    z.2.1*(z.1.B + z.1.α*z.2.2 - z.1.k*z.2.2^2)
def Vu (z : Params × ℝ × ℝ) := e.v z.1 + e.x z.1*z.2.2 + z.2.1*z.2.2

lemma Us0 (m : ℝ) : e.Us (ref d,0,m) = -rad d := by simp [Us,e.v0,e.x0]
lemma Vs0 (m : ℝ) : e.Vs (ref d,0,m) = d*rad d*m-1 := by simp [Vs]; ring
lemma Uu0 (m : ℝ) : e.Uu (ref d,0,m) = d*rad d-m := by simp [Uu]; ring
lemma Vu0 (m : ℝ) : e.Vu (ref d,0,m) = -rad d*m := by simp [Vu,e.v0,e.x0]

theorem stable_graph :
    ∃ f : Params × ℝ → ℝ, (∀ p, f (p,e.v p) = e.x p) ∧ lastD f (ref d,0) = slope d ∧
      ContDiffAt ℝ 12 f (ref d,0) ∧
      ∀ᶠ z in 𝓝 (ref d,(0:ℝ)), lastD f z * Y z.1 (f z) z.2 = X z.1 (f z) z.2 := by
  have hd := e.small_d.1
  have hr := rad_pos e.small_d
  have hs : 0 < 1+d := by linarith
  have hx := e.xc; have hv := e.vc; have ha := e.Ac; have hc := e.Cc
  have hu : ContDiffAt ℝ (⊤:ℕ∞) e.Us (ref d,0,slope d) := by unfold Us; fun_prop
  have hw : ContDiffAt ℝ (⊤:ℕ∞) e.Vs (ref d,0,slope d) := by
    unfold Vs Params.B Params.α Params.k
    fun_prop
  have hne : e.Us (ref d,0,slope d) ≠ 0 := (e.Us0 _).trans_ne (neg_ne_zero.mpr hr.ne')
  have he : e.Vs (ref d,0,slope d) = slope d * e.Us (ref d,0,slope d) := by
    rw [e.Us0,e.Vs0,slope]
    field_simp
    ring
  have hD : HasDerivAt (fun m => e.Vs (ref d,0,m) / e.Us (ref d,0,m)) (-d) (slope d) := by
    simp_rw [e.Us0,e.Vs0]
    exact ((((hasDerivAt_id' (slope d)).const_mul (d*rad d)).sub_const 1).div_const _).congr_deriv
      (by field_simp)
  have heq : ∀ᶠ p in 𝓝 (ref d), ∀ u m : ℝ,
      Y p (e.x p+u*m) (e.v p+u) = u * e.Us (p,u,m) ∧
      X p (e.x p+u*m) (e.v p+u) = u * e.Vs (p,u,m) := by
    filter_upwards [e.shifted] with p hp u m
    rw [(hp (u*m) u).1, (hp (u*m) u).2, Us, Vs]
    constructor <;> ring
  obtain ⟨f,hf,hf',hfc,_,ht⟩ := moving_graph (n := 12) (by decide)
    (X := fun p v x => Y p x v) (Y := fun p v x => X p x v)
    (hv.of_le (by simp)) (hx.of_le (by simp)) hd.le (hu.of_le (by simp))
    (hw.of_le (by simp)) hne he hD heq
  rw [e.v0] at hf' hfc ht
  exact ⟨f,hf,hf',hfc,ht⟩

theorem unstable_graph :
    ∃ g : Params × ℝ → ℝ, (∀ p, g (p,e.x p) = e.v p) ∧ lastD g (ref d,-rad d) = 0 ∧
      ContDiffAt ℝ 12 g (ref d,-rad d) ∧
      (∀ᶠ z in 𝓝 (ref d,-rad d), z.1.δ = 0 → g z = 0) ∧
      ∀ᶠ z in 𝓝 (ref d,-rad d), lastD g z * X z.1 z.2 (g z) = Y z.1 z.2 (g z) := by
  have hd := e.small_d.1
  have hr := rad_pos e.small_d
  have hx := e.xc; have hv := e.vc; have ha := e.Ac; have hc := e.Cc
  have hu : ContDiffAt ℝ (⊤:ℕ∞) e.Uu (ref d,0,0) := by
    unfold Uu Params.B Params.α Params.k
    fun_prop
  have hw : ContDiffAt ℝ (⊤:ℕ∞) e.Vu (ref d,0,0) := by unfold Vu; fun_prop
  have hne : e.Uu (ref d,0,0) ≠ 0 := by rw [e.Uu0,sub_zero]; positivity
  have he : e.Vu (ref d,0,0) = 0 * e.Uu (ref d,0,0) := by simp [e.Vu0]
  have hD : HasDerivAt (fun m => e.Vu (ref d,0,m) / e.Uu (ref d,0,m)) (-(d⁻¹)) 0 := by
    simp_rw [e.Uu0,e.Vu0]
    have hi := hasDerivAt_id' (0:ℝ)
    exact ((hi.const_mul (-rad d)).div (hi.const_sub (d*rad d))
      (by simpa only [sub_zero] using (mul_pos hd hr).ne')).congr_deriv (by simp; field_simp)
  have heq : ∀ᶠ p in 𝓝 (ref d), ∀ u m : ℝ,
      X p (e.x p+u) (e.v p+u*m) = u * e.Uu (p,u,m) ∧
      Y p (e.x p+u) (e.v p+u*m) = u * e.Vu (p,u,m) := by
    filter_upwards [e.shifted] with p hp u m
    rw [(hp u (u*m)).1, (hp u (u*m)).2, Uu, Vu]
    constructor <;> ring
  obtain ⟨g,hg,hg',hgc,hz,ht⟩ := moving_graph (n := 12) (by decide)
    (X := X) (Y := Y) (hx.of_le (by simp)) (hv.of_le (by simp))
    (inv_pos.mpr hd).le (hu.of_le (by simp)) (hw.of_le (by simp)) hne he hD heq
  rw [e.x0] at hg' hgc hz ht
  refine ⟨g,hg,hg',hgc,?_,ht⟩
  filter_upwards [hz,continuousAt_fst.eventually e.v_zero] with z hz' hv' hδ
  rw [hz' (by intro w; simp [Vu,hv' hδ]),hv' hδ]
  ring

end Point

theorem curves (h : Power.Negative.small d) : Nonempty (Curves d) := by
  obtain ⟨e⟩ := point h
  obtain ⟨f,hf,hfd,hfc,hst⟩ := e.stable_graph
  obtain ⟨g,hg,hgd,hgc,hz,hun⟩ := e.unstable_graph
  exact ⟨⟨e,f,g,hf,hg,hfc,hgc,hfd,hgd,hst,hun,hz⟩⟩

end CrossZero.Saddle
