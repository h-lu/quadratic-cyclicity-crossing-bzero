module

public import CrossZero.OrderBounds

@[expose] public section

/-! The logarithmic derivative detects the full critical multiplicity,
including in degenerate cases. -/

noncomputable section
open Set Filter Topology
namespace CrossZero.Params

variable {p : Params} {Q d : ℝ}

def ratio (p : Params) (Q : ℝ) := deriv p.FL Q / deriv p.FR Q

lemma openTurn.ratio_pos (h : p.openTurn Q) : 0 < p.ratio Q :=
  div_pos_of_neg_of_neg h.slopes.1 h.slopes.2

lemma openTurn.ratio_smooth (h : p.openTurn Q) : SmoothNear p.ratio Q := by
  have hr : SmoothNear (deriv p.FR) Q := h.2.2.smoothNear.derivative
  have hl : SmoothNear (deriv p.FL) Q := h.2.1.smoothNear.derivative
  filter_upwards [hl,hr,hr.here.continuousAt.eventually_ne h.slopes.2.ne] with u h₁ h₂ h₃
  exact h₁.div h₂ h₃

lemma openTurn.log_smooth (h : p.openTurn Q) :
    SmoothNear (fun u => Real.log (p.ratio u)) Q := by
  filter_upwards [h.ratio_smooth,h.ratio_smooth.here.continuousAt.eventually_ne h.ratio_pos.ne']
    with u hu hn
  exact hu.log hn

lemma openTurn.D_smooth (h : p.openTurn Q) (d : ℝ) : SmoothNear (p.D d) Q := by
  filter_upwards [h.log_smooth] with u hu
  exact contDiffAt_const.mul hu

theorem openTurn.deriv_order (h : p.openTurn Q) (hd : d ≠ 0) :
    zeroOrder (deriv p.f) Q = zeroOrder (p.D d) Q := by
  have hs : SmoothNear (fun u => p.ratio u - 1) Q :=
    Filter.Eventually.mono h.ratio_smooth fun _ hu => hu.sub contDiffAt_const
  have hv : SmoothNear (deriv p.FR) Q := h.2.2.smoothNear.derivative
  have he : ∀ᶠ u in 𝓝 Q, deriv p.f u = deriv p.FR u * (p.ratio u - 1) := by
    filter_upwards [h.2.1.smoothNear,h.2.2.smoothNear,
      hv.here.continuousAt.eventually_ne h.slopes.2.ne] with u hl hr hn
    have h₁ : HasDerivAt p.FL (deriv p.FL u) u := (hl.differentiableAt (by simp)).hasDerivAt
    have h₂ : HasDerivAt p.FR (deriv p.FR u) u := (hr.differentiableAt (by simp)).hasDerivAt
    have h₃ : HasDerivAt p.f (deriv p.FL u - deriv p.FR u) u := h₁.sub h₂
    rw [h₃.deriv,ratio,mul_sub,mul_div_cancel₀ _ hn,mul_one]
  have h₁ := zeroOrder_unit hs h.smoothNear.derivative hv.here.continuousAt h.slopes.2.ne he
  have h₂ := zeroOrder_unit h.log_smooth (h.D_smooth d)
    (continuousAt_const (y := d)) hd (.of_forall fun _ => rfl)
  exact h₁.trans ((zeroOrder_log h.ratio_smooth h.ratio_pos).symm.trans h₂.symm)

theorem openTurn.order_succ (h : p.openTurn Q) (hd : d ≠ 0) (hf : p.f Q = 0) :
    zeroOrder p.f Q = zeroOrder (p.D d) Q + 1 := by
  rw [zeroOrder_deriv hf,h.deriv_order hd]

theorem high_order_test :
    ∀ᶠ p : Params in 𝓝 0, ∀ Γ : Orbit, IsPeriodicOrbit p.field Γ → 64 < Qmax Γ →
      ∀ d : ℝ, d ≠ 0 → limitCycleMultiplicity p.field Γ = zeroOrder (p.D d) (Qmax Γ) + 1 := by
  filter_upwards [high_multiplicity] with p h Γ hΓ hh d hd
  obtain ⟨hr,ho,hm,_⟩ := h Γ hΓ hh
  exact hm.trans (ho.order_succ hd hr.2.2)

end CrossZero.Params
