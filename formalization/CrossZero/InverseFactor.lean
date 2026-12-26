module

public import CrossZero.LocalPrimitive

@[expose] public section

/-! An inverse integrating factor transports both arrival derivatives
to *the same* coordinate. Its positivity is only needed at one
turn. The whole trajectory is treated with the linear ODE, without
dividing by the factor at any interior point. -/
noncomputable section
open Set Filter Topology
namespace CrossZero

def InverseFactor (X : QuadField) (m : Plane → ℝ) : Prop :=
  Continuous m ∧ ∀ (σ : ℝ) (γ : ℝ → Plane) (t : ℝ),
    HasDerivAt γ ((σ • X).eval (γ t)) t →
      HasDerivAt (m ∘ γ) ((σ • X).div (γ t) * m (γ t)) t

theorem InverseFactor.transport {X : QuadField} {m : Plane → ℝ} (h : InverseFactor X m)
    {σ T : ℝ} {γ : ℝ → Plane} (hT : 0 < T) (hd : Segment (σ • X) γ T) :
    m (γ T) = Real.exp (∫ t in (0:ℝ)..T, (σ • X).div (γ t)) * m (γ 0) := by
  have ha := (σ • X).continuous_div.comp_continuousOn hd.continuousOn
  have he := ode_integrating_factor (y := m ∘ γ) (b := fun _ => 0) hT.le ha
    continuousOn_const (h.1.comp_continuousOn hd.continuousOn)
    (fun t ht => by
      simp only [Function.comp_apply,add_zero]
      exact (h.2 σ γ t (hd _ (Ico_subset_Icc_self ht))).hasDerivWithinAt)
    T (right_mem_Icc.mpr hT.le)
  simpa [Function.comp_def] using he

namespace Params
variable {p : Params} {σ Q : ℝ} {m : Plane → ℝ}

lemma regular.eventually_joint (h : p.regular Q) :
    ∀ᶠ v : Params × ℝ in 𝓝 (p,Q), v.1.regular v.2 := by
  have hc : ContinuousAt (fun v : Params × ℝ => v.1.Gq v.2) (p,Q) := by
    unfold Gq G B k α b δ
    fun_prop (disch := first | exact h.1.ne' | exact pow_ne_zero 2 h.1.ne')
  exact (continuousAt_snd.eventually (lt_mem_nhds h.1)).and (hc.eventually (gt_mem_nhds h.2))

theorem openTurn.eventually_joint (h : p.openTurn Q) :
    ∀ᶠ v : Params × ℝ in 𝓝 (p,Q), v.1.openTurn v.2 :=
  h.1.eventually_joint.and (h.2.1.smooth.2.and h.2.2.smooth.2)

lemma openTurn.eventually (h : p.openTurn Q) : ∀ᶠ t in 𝓝 Q, p.openTurn t :=
  ((tendsto_const_nhds (x := p)).prodMk_nhds tendsto_id).eventually h.eventually_joint

def density (p : Params) (m : Plane → ℝ) (r : ℝ) : ℝ :=
  (p.field.eval (0,r-1)).1 / m (0,r-1)

lemma transShot.density (h : p.transShot σ Q) (hm : InverseFactor p.field m)
    (hp : 0 < m (upperTurn p.δ Q)) :
    0 < m (0,p.arrival σ Q-1) ∧
    p.density m (p.arrival σ Q) * deriv (p.arrival σ) Q = p.Gq Q / m (upperTurn p.δ Q) := by
  obtain ⟨γ,hd,hz,hw,_,he⟩ := h.variation
  have hu := hm.transport h.hits.1 hd
  rw [hz,hw,h.endpoint] at hu
  rw [h.endpoint] at he
  refine ⟨hu.symm ▸ mul_pos (Real.exp_pos _) hp,?_⟩
  unfold Params.density
  rw [div_mul_eq_mul_div,he,hu,mul_div_mul_left _ _ (Real.exp_pos _).ne']

theorem openTurn.factor_identity (h : p.openTurn Q) (hf : p.f Q = 0)
    (hm : InverseFactor p.field m) (hp : 0 < m (upperTurn p.δ Q)) :
    p.FL =ᶠ[𝓝 Q] p.FR := by
  have he : p.FL Q = p.FR Q := sub_eq_zero.mp hf
  have hl : 0 < (p.field.eval (0,p.FL Q-1)).1 := by
    rw [FL,← h.2.1.endpoint]
    exact h.2.1.2.2.2
  have hw : 0 < m (0,p.FL Q-1) := (h.2.1.density hm hp).1
  have hc : Continuous (fun r : ℝ => ((0,r-1):Plane)) := by fun_prop
  have hc₁ := (p.field.continuous_eval.comp hc).fst
  have hc₂ := hm.1.comp hc
  have hd : ∀ᶠ r in 𝓝 (p.FL Q), ContinuousAt (p.density m) r ∧ 0 < p.density m r := by
    filter_upwards [(hc₁.tendsto (p.FL Q)).eventually (lt_mem_nhds hl),
      (hc₂.tendsto (p.FL Q)).eventually (lt_mem_nhds hw)] with r hr hs
    exact ⟨hc₁.continuousAt.div hc₂.continuousAt (ne_of_gt hs),div_pos hr hs⟩
  obtain ⟨P,hi,hP⟩ := local_primitive hd
  have ht : Tendsto p.FR (𝓝 Q) (𝓝 (p.FL Q)) := he.symm ▸ h.2.2.smooth_at.1.continuousAt.tendsto
  have hu : Tendsto p.FL (𝓝 Q) (𝓝 (p.FL Q)) := h.2.1.smooth_at.1.continuousAt.tendsto
  have he' : (P ∘ p.FL) =ᶠ[𝓝 Q] (P ∘ p.FR) := by
    refine eq_of_common_derivative (congrArg P he) ?_
    filter_upwards [ht.eventually hP,hu.eventually hP,h.eventually,
      (hm.1.continuousAt.comp (upperTurn_deriv p.δ h.2.1.1).continuousAt).eventually
        (lt_mem_nhds hp)] with t hr hl' hv hp'
    refine ⟨p.Gq t / m (upperTurn p.δ t),?_,?_⟩
    · exact (hl'.comp t (hv.2.1.smooth_at.1.differentiableAt
        (by simp)).hasDerivAt).congr_deriv (hv.2.1.density hm hp').2
    · exact (hr.comp t (hv.2.2.smooth_at.1.differentiableAt
        (by simp)).hasDerivAt).congr_deriv (hv.2.2.density hm hp').2
  exact he'.mono fun _ h' => hi h'

theorem openTurn.not_isolated (h : p.openTurn Q) (hf : p.f Q = 0)
    (hm : InverseFactor p.field m) (hp : 0 < m (upperTurn p.δ Q)) : ¬ IsolatedZero p.f Q :=
  not_isolated_of_eventually_zero ((h.factor_identity hf hm hp).mono fun _ e => sub_eq_zero.mpr e)

end Params
end CrossZero
