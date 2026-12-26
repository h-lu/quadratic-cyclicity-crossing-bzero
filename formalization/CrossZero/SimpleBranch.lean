module

public import CrossZero.RootContinuity
public import CrossZero.InverseFactor

@[expose] public section

/-! Local continuation of simple closed turns in the full normalized
parameter space. Each height selects one original periodic image. -/
noncomputable section
open Set Filter Topology Metric
namespace CrossZero
namespace Params

variable {p : Params} {Q M ε : ℝ}

def simpleRoot (p : Params) (Q : ℝ) : Prop :=
  1/2 < Q ∧ p.openTurn Q ∧ p.f Q = 0 ∧ p.D 1 Q ≠ 0

theorem simpleRoot.root (h : p.simpleRoot Q) : p.root Q :=
  ⟨h.2.1.1,h.2.1.passes,h.2.2.1⟩

theorem simpleRoot.spec (h : p.simpleRoot Q) :
    IsLimitCycle p.field (p.rootOrbit Q) ∧ IsHyperbolic p.field (p.rootOrbit Q) ∧
    Qmax (p.rootOrbit Q) = Q := by
  obtain ⟨hΓ,he⟩ := h.root.orbit h.1.le
  have hh : IsHyperbolic p.field (p.rootOrbit Q) := by
    rw [IsHyperbolic,h.2.1.multiplier h.1 h.root.2.2 hΓ he one_ne_zero,
      Ne,Real.exp_eq_one_iff,div_one]
    exact h.2.2.2
  exact ⟨hh.isLimitCycle hΓ,hh,he⟩

lemma openTurn.f_partial (h : p.openTurn Q) :
    deriv p.f Q = fderiv ℝ (fun v : Params × ℝ => v.1.f v.2) (p,Q) (0,1) :=
  ((h.f_joint_smooth.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt Q
    ((hasDerivAt_const Q p).prodMk (hasDerivAt_id' Q))).deriv

lemma openTurn.f_partial_cont (h : p.openTurn Q) :
    ContinuousAt (fun v : Params × ℝ => deriv v.1.f v.2) (p,Q) := by
  have hc := (h.f_joint_smooth.continuousAt_fderiv (by simp)).clm_apply
    (continuousAt_const (y := ((0,1) : Params × ℝ)))
  exact hc.congr (h.eventually_joint.mono fun _ hv => hv.f_partial.symm)

theorem simpleRoot.continue_height (h : p.simpleRoot Q) :
    ∃ u : Params → ℝ, u p = Q ∧ ContDiffAt ℝ (⊤ : ℕ∞) u p ∧
      (∀ᶠ a in 𝓝 p, ContDiffAt ℝ 1 u a ∧ a.simpleRoot (u a)) ∧
      ∀ᶠ v : Params × ℝ in 𝓝 (p,Q), v.1.f v.2 = 0 ↔ u v.1 = v.2 := by
  have ho := h.2.1
  have hd := (ho.f_smooth.differentiableAt (by simp)).hasDerivAt
  have hn := mt (ho.critical_iff one_ne_zero).mp h.2.2.2
  obtain ⟨u,hu,hc,he,hf⟩ := implicit_time ho.f_joint_smooth h.2.2.1 hd hn
  have ht : Tendsto (fun a => (a,u a)) (𝓝 p) (𝓝 (p,Q)) := by
    rw [← hu]
    exact tendsto_id.prodMk_nhds hc.continuousAt
  refine ⟨u,hu,hc,?_,hf⟩
  have hc₁ : ContDiffAt ℝ 1 u p := hc.of_le (by simp)
  filter_upwards [he,hc₁.eventually (by simp),ht.eventually ho.eventually_joint,
    ht.eventually (ho.f_partial_cont.eventually_ne hn),
    ht.snd_nhds.eventually (lt_mem_nhds h.1)] with a ha hs hu' hn' hq
  exact ⟨hs,hq,hu',ha,mt (hu'.critical_iff one_ne_zero).mpr hn'⟩

theorem simpleRoot.continue_orbit {u : Params → ℝ}
    (hc : ContinuousAt u p) (hs : ∀ᶠ a in 𝓝 p, a.simpleRoot (u a)) :
    Tendsto (fun a => cycleHausdorffDist (a.rootOrbit (u a))
      (poincareEmbed '' p.rootOrbit (u p))) (𝓝 p) (𝓝 0) := by
  have h := hs.self_of_nhds
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hs,(tendsto_id.prodMk_nhds hc.tendsto).eventually
    (h.root.close_images h.1 h.2.1 hε)] with a ha he
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (show 0 ≤ cycleHausdorffDist _ _ from
    hausdorffDist_nonneg)]
  exact he ha.root

end Params
end CrossZero
