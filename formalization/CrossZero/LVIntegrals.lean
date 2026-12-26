module

public import CrossZero.Phase

@[expose] public section

/-! The two primitives in separated coordinates, with their effective
domains verified before using the fundamental theorem of calculus. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.Params.LV

def P (p : Params) (u : ℝ) := 1+p.b*u+p.B*u^2
def R (v : ℝ) (z : Plane) := z.1 / U v (q z)
def kinetic (p : Params) (u : ℝ) := ∫ x in (0:ℝ)..u, x/P p x
def potential (v u : ℝ) := ∫ x in (1:ℝ)..u, A v x/(x*U v x)
def integral (p : Params) (v : ℝ) (z : Plane) := kinetic p (R v z) - potential v (q z)

variable {p : Params} {v u σ : ℝ} {γ : ℝ → Plane} {t : ℝ}

lemma kinetic_deriv (hp : ∀ r ∈ uIcc 0 u, 0 < P p r) :
    HasDerivAt (kinetic p) (u/P p u) u := by
  have ho : IsOpen {r | 0 < P p r} := isOpen_lt continuous_const (by unfold P; fun_prop)
  have hc : ContinuousOn (fun r => r/P p r) {r | 0 < P p r} :=
    fun r hr => (continuousAt_id.div (show ContinuousAt (P p) r by unfold P; fun_prop) (ne_of_gt hr)).continuousWithinAt
  have hu : u ∈ {r | 0 < P p r} := hp u right_mem_uIcc
  exact intervalIntegral.integral_hasDerivAt_right ((hc.mono (show uIcc 0 u ⊆
    {r | 0 < P p r} from fun r hr => hp r hr)).intervalIntegrable)
    (hc.stronglyMeasurableAtFilter ho _ hu) (hc.continuousAt (ho.mem_nhds hu))

lemma potential_deriv (hv : |v| ≤ 1/64) (hu : 0 < u) (hU : 0 < U v u) :
    HasDerivAt (potential v) (A v u/(u*U v u)) u := by
  let S := {r : ℝ | 0 < r ∧ 0 < U v r}
  have hv' : Continuous (U v) := by unfold U; fun_prop
  have ha : Continuous (A v) := by unfold A; fun_prop
  have ho : IsOpen S := (isOpen_lt (continuous_const (y := (0:ℝ))) continuous_id).inter
    (isOpen_lt (continuous_const (y := (0:ℝ))) hv')
  have hc : ContinuousOn (fun r => A v r/(r*U v r)) S :=
    fun r hr => (ha.continuousAt.div (continuousAt_id.mul hv'.continuousAt)
      (mul_pos hr.1 hr.2).ne').continuousWithinAt
  have hs : uIcc 1 u ⊆ S := by
    intro r hr
    have h₁ : 0 < U v 1 := by unfold U; linarith [(abs_le.mp hv).1]
    refine ⟨(lt_min zero_lt_one hu).trans_le hr.1,?_⟩
    unfold U at h₁ hU ⊢
    rw [mem_uIcc] at hr
    rcases hr with ⟨h,h'⟩|⟨h,h'⟩ <;> rcases le_total v 0 with hh|hh <;> nlinarith
  have hm : u ∈ S := ⟨hu,hU⟩
  exact intervalIntegral.integral_hasDerivAt_right (hc.mono hs).intervalIntegrable
    (hc.stronglyMeasurableAtFilter ho _ hm) (hc.continuousAt (ho.mem_nhds hm))

lemma potential_strict (hv : |v| ≤ 1/64) :
    StrictMonoOn (potential v) (Ioo 0 (1/2)) := by
  have hd (r : ℝ) (hr : r ∈ Ioo 0 (1/2)) :
      HasDerivAt (potential v) (A v r/(r*U v r)) r ∧ 0 < A v r/(r*U v r) := by
    have hU : 0 < U v r := by unfold U; nlinarith [hr.1,hr.2,(abs_le.mp hv).1]
    have hA : 0 < A v r := by unfold A; nlinarith [hr.1,hr.2,(abs_le.mp hv).2]
    exact ⟨potential_deriv hv hr.1 hU,div_pos hA (mul_pos hr.1 hU)⟩
  refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun r hr => (hd r hr).1.continuousAt.continuousWithinAt) ?_
  rw [interior_Ioo]
  exact fun r hr => ((hd r hr).1.deriv.symm ▸ (hd r hr).2)

lemma R_deriv (h : locus p v) (hδ : p.δ = 0)
    (hd : HasDerivAt γ ((σ • p.field).eval (γ t)) t) (hU : 0 < U v (q (γ t))) :
    HasDerivAt (R v ∘ γ) (σ * A v (q (γ t)) * P p (R v (γ t))) t := by
  have hx := deriv_x hd
  have hq : HasDerivAt (fun u => q (γ u)) ((σ • p.field).eval (γ t)).2 t :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd).const_add 1
  rw [QuadField.eval_smul,Prod.smul_fst,smul_eq_mul,hor h] at hx
  rw [QuadField.eval_smul,field,Y_eval] at hq
  simp only [Prod.smul_snd,smul_eq_mul,hδ,add_zero] at hq
  refine (hx.div ((hq.const_mul v).const_add 1) hU.ne').congr_deriv ?_
  unfold R U at *
  unfold P A
  field_simp
  linear_combination σ*(γ t).1^2*q (γ t) * h.2.1

lemma integral_deriv (h : locus p v) (hf : flat p v) (hδ : p.δ = 0)
    (hd : HasDerivAt γ ((σ • p.field).eval (γ t)) t) (hq : 0 < q (γ t))
    (hU : 0 < U v (q (γ t))) (hP : ∀ r ∈ uIcc 0 (R v (γ t)), 0 < P p r) :
    HasDerivAt (integral p v ∘ γ) 0 t := by
  have hr : HasDerivAt (fun u => q (γ u)) ((σ • p.field).eval (γ t)).2 t :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd).const_add 1
  rw [QuadField.eval_smul,field,Y_eval] at hr
  simp only [Prod.smul_snd,smul_eq_mul,hδ,add_zero] at hr
  refine (((kinetic_deriv hP).comp t (R_deriv h hδ hd hU)).sub
    ((potential_deriv hf.1 hq hU).comp t hr)).congr_deriv ?_
  have hp := hP _ right_mem_uIcc
  unfold R at *
  field_simp
  ring

end CrossZero.Params.LV
