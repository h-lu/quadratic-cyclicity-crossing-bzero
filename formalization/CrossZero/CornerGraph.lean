module

public import CrossZero.CornerField

@[expose] public section

/-! Solve directly for the factor of the invariant graph by H.
The scheme remains regular on both sides of the moving equilibrium. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Corner
open Horizontal Fiber Saddle
variable {c s t u v a w κ y : ℝ} {p : Settings} {x : Family} {z : Plane}

abbrev Par := ℝ × Settings
abbrev Lift := Par × Plane
abbrev Line := Par × ℝ
def box := Icc (-1:ℝ) 1
def arg (q : Par) (y : ℝ) : Family := (origin+q.2,q.1*y)
def par (κ : ℝ) (p : Settings) : Par := (κ,p-origin)
def localize (κ : ℝ) (x : Family) : Line := (par κ x.1,x.2/κ)

lemma arg_local (hκ : 0 < κ) (x : Family) :
    arg (localize κ x).1 (localize κ x).2 = x := by
  simp [arg,localize,par,mul_div_cancel₀ _ hκ.ne']

lemma focus (_hκ : 0 < κ) : Tendsto (localize κ) (𝓝 tip) (𝓝 ((κ,0),0)) := by
  simpa [tip,localize,par] using
    (show Continuous (localize κ) by unfold localize par;fun_prop).tendsto tip

lemma choose_scale {T : Par → Prop} (h : ∀ᶠ q in 𝓝 0, T q) :
    ∃ κ > (0:ℝ), ∀ᶠ q in 𝓝 ((κ,0):Par), T q := by
  have ht : Tendsto (fun r : ℝ => (r,(0:Settings))) (𝓝[>] 0) (𝓝 0) :=
    (show ContinuousAt (fun r : ℝ => (r,(0:Settings))) 0 by fun_prop).continuousWithinAt
  exact (eventually_mem_nhdsWithin.and (ht.eventually (eventually_eventually_nhds.mpr h))).exists

def residual (c : ℝ) (x : Family) (m : ℝ) :=
  (x.2*lastD (H c) x-C c x.1*H c x)*m^2+A c x*m-1

def revField (c : ℝ) (z : Lift) : Plane :=
  let x := arg z.1 z.2.1
  let m := 1+z.2.2
  (-z.2.1*H c x*m,residual c x m)

lemma revField_c (c : ℝ) : ContDiff ℝ 19 (revField c) := by
  let r (z : Lift) := arg z.1 z.2.1
  have hr : ContDiff ℝ 19 r := by unfold r arg;fun_prop
  have hh := (H_c c).comp hr
  have hd : ContDiff ℝ 19 (lastD (H c)) :=
    contDiff_iff_contDiffAt.mpr fun _ => lastD_smooth (n := 19) (H_c c).contDiffAt
  have hm : ContDiff ℝ 19 (fun z : Lift => 1+z.2.2) := contDiff_const.add contDiff_snd.snd
  exact ((contDiff_snd.fst.neg.mul hh).mul hm).prodMk
    (((((hr.snd.mul (hd.comp hr)).sub (((C_c c).comp hr.fst).mul hh)).mul
      (hm.pow 2)).add (((A_c c).comp hr).mul hm)).sub contDiff_const)

structure Graph (c : ℝ) where
  m : Family → ℝ
  smooth : ContDiff ℝ 19 m
  pos : ∀ x, 0 < m x
  law : ∀ᶠ x in 𝓝 tip, -x.2*H c x*m x*lastD m x = residual c x (m x)

lemma pulled {g : Line → ℝ} {q : Par} (hg : ContDiff ℝ 19 g)
    (h : sectionTangent (revField c) g q y) :
    -y*H c (arg q y)*(1+g (q,y))*lastD g (q,y) = residual c (arg q y) (1+g (q,y)) := by
  have hh := ((hg.differentiable (by norm_num)) (q,y)).hasFDerivAt.comp_hasDerivAt y
    ((hasDerivAt_const y q).prodMk (hasDerivAt_id' y))
  rw [show lastD g (q,y) = fderiv ℝ g (q,y) (0,1) from hh.deriv,← smul_eq_mul,← map_smul,Prod.smul_mk,smul_zero,smul_eq_mul,mul_one]
  exact h

theorem graph (c : ℝ) : Nonempty (Graph c) := by
  obtain ⟨g,hg⟩ := param_graph (W := revField c) (n := 18) (ε := 1/2) (still ℝ)
    (show IsCompact box from isCompact_Icc) (by norm_num)
    (fun _ _ _ _ => (revField_c c).contDiffAt) (fun y _ v _ => by
      simp [revField,arg,residual,still])
  obtain ⟨κ,hκ,h⟩ := choose_scale hg.law
  let m (x : Family) := 1+g (localize κ x)
  have hm : ContDiff ℝ 19 m := contDiff_const.add (hg.smooth.comp
    (f := localize κ) (by unfold localize par;fun_prop))
  refine ⟨⟨m,hm,fun x => ?_,?_⟩⟩
  · have hh := hg.bound (localize κ x).1 (localize κ x).2
    rw [Real.norm_eq_abs] at hh
    unfold m
    linarith [(abs_le.mp hh).1]
  have ht := focus hκ
  filter_upwards [ht.fst_nhds.eventually h,ht.snd_nhds.eventually
    (show box ∈ 𝓝 0 from Icc_mem_nhds (by norm_num) (by norm_num))] with x hx hy
  have he := pulled hg.smooth (hx _ hy).1
  rw [arg_local hκ x] at he
  have hd : HasDerivAt (fun t => m (x.1,t))
      (lastD g (localize κ x)*(1/κ)) x.2 :=
    ((lastD_eq (n := 18) hg.smooth.contDiffAt (x := localize κ x)).comp x.2
      ((hasDerivAt_id' x.2).div_const κ)).const_add _
  rw [lastD,hd.deriv]
  change -(x.2/κ)*H c x*m x*lastD g (localize κ x) = _ at he
  convert he using 1
  ring

end CrossZero.UpperArc.Corner
