module

public import CrossZero.ProfileIFT

@[expose] public section

/-! A rescaled passage with zero forcing at the base parameter.
Finite (rather than infinite) differentiability is allowed. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped unitInterval ContDiff
namespace CrossZero.Saddle

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    {n : ℕ} {p : P}

def extend (u : C(I,ℝ)) (s : ℝ) := ∫ t in (0:ℝ)..s, u (clip t)

lemma extend_deriv (u : C(I,ℝ)) (s : ℝ) : HasDerivAt (extend u) (u (clip s)) s := by
  have hc := u.continuous.comp continuous_clip
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

def intOp : C(I,ℝ) →L[ℝ] C(I,ℝ) := volterraInt (le_refl 0) zero_le_one

lemma intOp_def (u : C(I,ℝ)) (s : I) : intOp u s = extend u s := rfl

theorem profile_ode (hn : 1 ≤ n) {f : P × ℝ × ℝ → ℝ}
    (hc : ∀ t ∈ I, ContDiffAt ℝ n f (p,t,0))
    (hz : ∀ t ∈ I, ∀ v, f (p,t,v) = 0) :
    ∃ S : P → C(I,ℝ), ContDiffAt ℝ n S p ∧ S p = 0 ∧
      ∀ᶠ q in 𝓝 p, ∃ y : ℝ → ℝ, y 0 = 0 ∧ (∀ t : I, y t = S q t) ∧
        ∀ t ∈ I, HasDerivAt y (f (q,t,y t)) t := by
  let A : P × C(I,ℝ) → P × C(I,ℝ × ℝ) :=
    fun x => (x.1,inputLine (1,x.2))
  have ha : ContDiffAt ℝ n A (p,0) := by unfold A; fun_prop
  have hca : ∀ t : I, ContDiffAt ℝ n f ((A (p,0)).1,(A (p,0)).2 t) := by
    intro t
    change ContDiffAt ℝ n f (p,1 * (t:ℝ),0)
    rw [one_mul]
    exact hc t t.property
  have he : ∀ᶠ u in 𝓝 (A (p,0)), ∀ t : I, nemytskiiMap f u t = f (u.1,u.2 t) :=
    nemytskiiMap_eventuallyEq_of_continuous fun t =>
      contDiffAt_zero.mp ((hca t).of_le (by simp))
  let G := nemytskiiMap f ∘ A
  have hg : ContDiffAt ℝ n G (p,0) :=
    (contDiffAt_nemytskii_nat n _ f _ _ hca he).comp (p,0) (f := A) ha
  have he' : ∀ᶠ x in 𝓝 (p,(0:C(I,ℝ))), ∀ t : I, G x t = f (x.1,t,x.2 t) := by
    filter_upwards [ha.continuousAt.eventually he] with x hx t
    exact (hx t).trans (by change f (x.1,1 * (t:ℝ),x.2 t) = _; rw [one_mul])
  let F := intOp ∘ G
  have hF : ContDiffAt ℝ n F (p,0) := intOp.contDiff.contDiffAt.comp _ hg
  have h0 : ∀ᶠ w in 𝓝 (0:C(I,ℝ)), F (p,w) = 0 := by
    have ht : ContinuousAt (fun w => (p,w)) (0:C(I,ℝ)) := by fun_prop
    filter_upwards [ht.eventually he'] with w hw
    have hw' : G (p,w) = 0 := ContinuousMap.ext fun t => (hw t).trans (hz t t.property _)
    exact (congrArg intOp hw').trans (map_zero _)
  have hd : HasFDerivAt (𝕜 := ℝ) (fun w => F (p,w)) 0 0 :=
    (hasFDerivAt_const _ _).congr_of_eventuallyEq h0
  obtain ⟨S,hs,hsc,hu⟩ := fixedLocal hn hF h0.self_of_nhds hd
  refine ⟨S,hsc,hs,?_⟩
  have ht : Tendsto (fun q => (q,S q)) (𝓝 p) (𝓝 (p,0)) := by
    rw [← hs]; exact continuousAt_id.prodMk hsc.continuousAt
  filter_upwards [ht.eventually (hu.and he')] with q hq
  have heq : intOp (G (q,S q)) = S q := hq.1.mpr rfl
  let y := extend (G (q,S q))
  have hy (s : I) : y s = S q s := DFunLike.congr_fun heq s
  refine ⟨y,by simp [y,extend],hy,?_⟩
  intro t ht'
  let s : I := ⟨t,ht'⟩
  change HasDerivAt y (f (q,(s:ℝ),y s)) s
  rw [hy,← hq.2 s]
  simpa only [clip_coe] using extend_deriv (G (q,S q)) s

end CrossZero.Saddle
