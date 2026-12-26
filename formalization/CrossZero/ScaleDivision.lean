module

public import CrossZero.CenterDivision

@[expose] public section

/-! Remove one scale power before dividing on the two centre
axes. Only positive scales are used to test the centre identities. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Center
open Defect Fiber
variable {a k T G A : ℝ} {F : Axes → ℝ}

def origin (a k T G A : ℝ) : Axes := (((basePt k T,a),G),A)
def rad (x : Axes) : ℝ := x.1.1.1.1.1
def coef (x : Axes) : ℝ := x.1.1.2*x.1.2
def face (x : Axes) := origin x.1.1.2 x.1.1.1.1.2 x.1.1.1.2 x.1.2 x.2
def interchange (x : Axes) : Axes :=
  (((((x.2,x.1.1.1.1.2),x.1.1.1.2),x.1.1.2),x.1.2),rad x)
def radial (F : Axes → ℝ) := divide (F ∘ interchange) ∘ interchange

@[simp] lemma rad_origin (a k T G A : ℝ) : rad (origin a k T G A) = 0 := rfl
@[simp] lemma coef_origin (a k T G A : ℝ) : coef (origin a k T G A) = a*G := rfl
@[simp] lemma face_origin (a k T G A : ℝ) : face (origin a k T G A) = origin a k T G A := rfl
@[fun_prop] lemma rad_c {n : ℕ∞ω} : ContDiff ℝ n rad := by unfold rad;fun_prop
@[fun_prop] lemma coef_c {n : ℕ∞ω} : ContDiff ℝ n coef := by unfold coef;fun_prop
@[fun_prop] lemma face_c {n : ℕ∞ω} : ContDiff ℝ n face := by unfold face origin basePt;fun_prop
@[fun_prop] lemma interchange_c {n : ℕ∞ω} : ContDiff ℝ n interchange := by unfold interchange;fun_prop

lemma radial_mul (F : Axes → ℝ) (x : Axes) : rad x*radial F x = F x - F (face x) :=
  divide_mul (F ∘ interchange) (interchange x)

lemma radial_c (h : ContDiffAt ℝ 4 F (origin a k T G A)) :
    ContDiffAt ℝ 3 (radial F) (origin a k T G A) := by
  have he := h.comp (interchange (origin a k T G A)) (f := interchange)
    interchange_c.contDiffAt
  exact (divide_smooth_zero (n := 2) (p := (interchange (origin a k T G A)).1) he).comp
    (origin a k T G A) (f := interchange) interchange_c.contDiffAt

def Vanishes (F : Axes → ℝ) (p : Axes) :=
  ∀ᶠ x in 𝓝 p, 0 < rad x → x.2 = 0 → coef x = 0 → F x = 0

def LinearFace (F U V : Axes → ℝ) (p : Axes) :=
  ∀ᶠ x in 𝓝 p, F (face x) = x.2 * U x + coef x * V x

lemma Vanishes.radial {p : Axes} {U V : Axes → ℝ}
    (h : Vanishes F p) (h₀ : LinearFace F U V p) : Vanishes (radial F) p := by
  filter_upwards [h,h₀] with x hx hn hr hA hC
  apply (mul_eq_zero.mp (show rad x * Center.radial F x = 0 from ?_)).resolve_left hr.ne'
  rw [radial_mul,hx hr hA hC,hn,hA,hC]
  ring

lemma decompose_axes (h : ContDiffAt ℝ 3 F (origin a k T G A))
    (h₀ : ContDiffAt ℝ 3 F (origin a k T 0 0))
    (hv : Vanishes F (origin a k T G A)) (hz : Vanishes F (origin a k T 0 0)) :
    ∃ U V : Axes → ℝ, ContinuousAt U (origin a k T G A) ∧ ContinuousAt V (origin a k T G A) ∧
      ∀ᶠ x in 𝓝 (origin a k T G A), 0 < rad x → F x = x.2 * U x + coef x * V x := by
  by_cases hA : A = 0
  · subst A
    let j (x : Two Triple) : Axes := ((x.1,0),0)
    have hj : ContinuousAt j ((basePt k T,a),G) := by unfold j;fun_prop
    have hG : ∀ᶠ x in 𝓝 ((basePt k T,a),G), x.1.1 ∈ cone → F (j x) = 0 := by
      filter_upwards [hj.eventually hz] with x hx hr
      exact hx hr rfl (mul_zero _)
    have hs : a = 0 → ∀ᶠ x in 𝓝 ((basePt k T,a),G), x.1.1 ∈ cone →
        F (((x.1.1,0),x.2),0) = 0 ∧ F (((x.1.1,0),0),0) = 0 := by
      intro ha
      subst a
      have hc : ContinuousAt (fun x : Two Triple => (((x.1.1,(0:ℝ)),x.2),(0:ℝ)))
          ((basePt k T,0),G) := by fun_prop
      have hd : ContinuousAt (fun x : Two Triple => (((x.1.1,(0:ℝ)),(0:ℝ)),(0:ℝ)))
          ((basePt k T,0),G) := by fun_prop
      filter_upwards [hc.eventually hv,hd.eventually hz] with x h₁ h₂ hr
      exact ⟨h₁ hr rfl (zero_mul _),h₂ hr rfl (zero_mul _)⟩
    obtain ⟨U,V,hU,hV,he⟩ := three_factors (n := 0) h h₀ hG hs
    exact ⟨U,V,hU.continuousAt,hV.continuousAt,he⟩
  · refine ⟨fun x => F x/x.2,fun _ => 0,h.continuousAt.div continuousAt_snd hA,
      continuousAt_const,?_⟩
    filter_upwards [continuousAt_snd.eventually_ne hA] with x hx _
    rw [mul_div_cancel₀ _ hx,mul_zero,add_zero]

end CrossZero.UpperArc.Center
