module

public import CrossZero.PathInequality

@[expose] public section

/-! Differentiate the right limiting action with respect to the
field parameter. A uniform quadratic margin dominates the derivative. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Transition
open Horizontal UpperArc
variable {a b c h r v t y u g δ s β ε γ ξ θ Q : ℝ} {p : Settings}
open MeasureTheory

lemma rightAction_pos : 0 < rightAction 0 := by
  have hu := one_div_pos.mpr R_pos
  have hd : Continuous (dual (rightP 0)) := by unfold dual;fun_prop
  have hc : ContinuousOn (inverseRate (rightP 0)) (Icc (0:ℝ) (1/uR)) :=
    continuousOn_id.div hd.continuousOn (fun s hs => (right_ord.2 s hs).ne')
  refine intervalIntegral.integral_pos hu hc (fun t ht =>
    div_nonneg ht.1.le (right_ord.2 t (Ioc_subset_Icc_self ht)).le)
    ⟨_,right_mem_Icc.mpr hu.le,div_pos hu (right_ord.2 _ (right_mem_Icc.mpr hu.le))⟩

def rateG (g t : ℝ) := t^3/(dual (rightP g) t)^2

lemma rateG_cont (h : Ordinary (rightP g) uR) :
    ContinuousOn (rateG g) (Icc 0 (1/uR)) := by
  have hd : Continuous (dual (rightP g)) := by unfold dual;fun_prop
  exact (continuousOn_id.pow 3).div (hd.pow 2).continuousOn
    (fun _ ht => (sq_pos_of_pos (h.2 _ ht)).ne')

lemma rateG_deriv (ht : 0 < dual (rightP g) t) :
    HasDerivAt (fun g => inverseRate (rightP g) t) (-rateG g t) g := by
  have hd : HasDerivAt (fun x => dual (rightP x) t) (1*t^2) g :=
    ((hasDerivAt_id' g).mul_const (t^2)).const_add (1-(rightP 0).b*t)
  refine ((hasDerivAt_const g t).div hd ht.ne').congr_deriv ?_
  unfold rateG
  ring

lemma rightAction_deriv : deriv rightAction 0 < 0 := by
  obtain ⟨ρ,hρ,he⟩ := right_ord.strong
  have htc : ContinuousAt (fun g => (rightP g,uR)) 0 := by
    unfold rightP leftP data Settings.flip Settings.a Settings.m Settings.k Settings.b
      Settings.g Settings.δ
    fun_prop
  let S := {g | Strong ρ (rightP g) uR}
  have hs : S ∈ 𝓝 (0:ℝ) := htc.eventually he
  have hd (g : ℝ) (hg : Ordinary (rightP g) uR) :
      ContinuousOn (inverseRate (rightP g)) (Icc 0 (1/uR)) :=
    continuousOn_id.div (show Continuous (dual (rightP g)) by unfold dual;fun_prop).continuousOn
      (fun t ht => (hg.2 _ ht).ne')
  have hu := one_div_pos.mpr R_pos
  have h₁ := rateG_cont right_ord
  have hi : 0 < ∫ t in (0:ℝ)..(1/uR), rateG 0 t := by
    refine intervalIntegral.integral_pos hu h₁ (fun t ht =>
      div_nonneg (pow_nonneg ht.1.le _) (sq_nonneg _)) ⟨_,right_mem_Icc.mpr hu.le,?_⟩
    exact div_pos (pow_pos hu _) (sq_pos_of_pos (right_ord.2 _ (right_mem_Icc.mpr hu.le)))
  let bound (t : ℝ) := t^3/ρ^2
  have hb : Continuous bound := by unfold bound;fun_prop
  suffices hh : HasDerivAt rightAction (∫ t in (0:ℝ)..(1/uR), -rateG 0 t) 0 by
    rw [hh.deriv,intervalIntegral.integral_neg]
    exact neg_neg_of_pos hi
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun g => inverseRate (rightP g)) (F' := fun g t => -rateG g t)
    hs ?_ ((hd 0 right_ord).intervalIntegrable_of_Icc hu.le) ?_ ?_
      (hb.intervalIntegrable 0 (1/uR)) ?_).2
  · rw [uIoc_of_le hu.le]
    filter_upwards [hs] with g hg
    exact ((hd g (Strong.ordinary hg hρ)).mono Ioc_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioc
  · rw [uIoc_of_le hu.le]
    exact (h₁.neg.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · rw [uIoc_of_le hu.le]
    refine ae_of_all _ fun t ht x hx => ?_
    have h : ρ ≤ dual (rightP x) t := by
      have hh := (show Strong ρ (rightP x) uR from hx).2 _ (Ioc_subset_Icc_self ht)
      nlinarith [mul_nonneg hρ.le (sq_nonneg t)]
    rw [norm_neg,Real.norm_eq_abs,rateG,abs_of_nonneg
      (div_nonneg (pow_nonneg ht.1.le _) (sq_nonneg _))]
    exact div_le_div_of_nonneg_left (pow_nonneg ht.1.le 3) (sq_pos_of_pos hρ)
      (pow_le_pow_left₀ hρ.le h 2)
  · rw [uIoc_of_le hu.le]
    exact ae_of_all _ fun t ht x hx =>
      rateG_deriv ((Strong.ordinary hx hρ).2 _ (Ioc_subset_Icc_self ht))

end CrossZero.Transition
