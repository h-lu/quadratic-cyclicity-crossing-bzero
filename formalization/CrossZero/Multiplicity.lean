module

public import CrossZero.Isolation

@[expose] public section

/-! The shooting multiplicity is the true section-independent cycle
multiplicity. The same return comparison gives the Floquet multiplier. -/

noncomputable section
open Set Filter Topology
namespace CrossZero

lemma IsPeriodicOrbit.limit_of_finite_order {X : QuadField} {Γ : Orbit}
    (h : IsPeriodicOrbit X Γ) (hm : limitCycleMultiplicity X Γ < ⊤) : IsLimitCycle X Γ := by
  obtain ⟨z,hz⟩ := h.nonempty
  obtain ⟨_,_,_,_,_,hr⟩ := exists_isFirstReturnMap_of_periodicOrbit h hz
  rw [limitCycleMultiplicity_eq_returnMultiplicity hr] at hm
  exact isLimitCycle_of_returnMultiplicity_lt_top hr hm

lemma IsHyperbolic.isLimitCycle {X : QuadField} {Γ : Orbit}
    (h : IsHyperbolic X Γ) (hΓ : IsPeriodicOrbit X Γ) : IsLimitCycle X Γ :=
  hΓ.limit_of_finite_order (by
    rw [(isHyperbolic_iff_limitCycleMultiplicity_eq_one hΓ).mp h]; simp)

namespace Params

variable {p : Params} {Q σ d : ℝ} {Γ : Orbit}

lemma transShot.smoothNear (h : p.transShot σ Q) : SmoothNear (p.arrival σ) Q :=
  ((tendsto_const_nhds (x := p)).prodMk_nhds tendsto_id).eventually
    (h.smooth.2.mono fun _ h' => h'.smooth_at.1)

lemma openTurn.smoothNear (h : p.openTurn Q) : SmoothNear p.f Q := by
  filter_upwards [h.2.1.smoothNear,h.2.2.smoothNear] with t hl hr
  exact hl.sub hr

/-- All orders, and isolation in both directions. -/
theorem openTurn.order (h : p.openTurn Q) (hQ : 1/2 < Q) (hf : p.f Q = 0)
    (hΓ : IsPeriodicOrbit p.field Γ) (he : Qmax Γ = Q) :
    limitCycleMultiplicity p.field Γ = zeroOrder p.f Q ∧
      (IsLimitCycle p.field Γ ↔ IsolatedZero p.f Q) := by
  obtain ⟨T,P,τ,δ,hr⟩ := h.bottom_map hΓ he
  let φ := fun t => p.FR (Q+t) - p.FL Q
  have hφ : SmoothNear φ 0 := by
    filter_upwards [h.2.2.smoothNear.shift] with t ht
    exact ht.sub contDiffAt_const
  have h0 : φ 0 = 0 := by
    unfold φ
    rw [add_zero,sub_eq_zero]
    exact (sub_eq_zero.mp hf).symm
  have hv : HasDerivAt p.FR (deriv p.FR Q) (Q+0) := by
    rw [add_zero]
    exact (h.2.2.smooth_at.1.differentiableAt (by simp)).hasDerivAt
  have hd : deriv φ 0 ≠ 0 := ((hv.comp_const_add Q 0).sub_const (p.FL Q)).deriv.trans_ne
    h.slopes.2.ne
  refine hr.transport_order h.smoothNear hφ h0 hd ?_
  have ht : Tendsto (fun t => Q+t) (𝓝 0) (𝓝 Q) := by
    simpa using (tendsto_const_nhds (x := Q)).add (tendsto_id (x := 𝓝 (0:ℝ)))
  filter_upwards [ht.eventually (h.return_identity hQ hf hr)] with t ht'
  unfold f φ
  rw [ht'.1]
  ring

theorem openTurn.multiplier (h : p.openTurn Q) (hQ : 1/2 < Q) (hf : p.f Q = 0)
    (hΓ : IsPeriodicOrbit p.field Γ) (he : Qmax Γ = Q) (hd : d ≠ 0) :
    floquetMultiplier p.field Γ = Real.exp (p.D d Q / d) := by
  obtain ⟨T,P,τ,δ,hr⟩ := h.bottom_map hΓ he
  have h₁ : HasDerivAt p.FL (deriv p.FL Q) Q :=
    (h.2.1.smooth_at.1.differentiableAt (by simp)).hasDerivAt
  have h₂ : HasDerivAt p.FR (deriv p.FR Q) Q :=
    (h.2.2.smooth_at.1.differentiableAt (by simp)).hasDerivAt
  have hP : HasDerivAt P (deriv P 0) (p.FR Q - p.FL Q) := by
    rw [show p.FR Q = p.FL Q from (sub_eq_zero.mp hf).symm,sub_self]
    exact (hr.smooth.differentiableAt (by simp)).hasDerivAt
  have heq : (fun u => p.FL u - p.FL Q) =ᶠ[𝓝 Q] P ∘ (fun u => p.FR u - p.FL Q) :=
    (h.return_identity hQ hf hr).mono fun _ hu => hu.1.symm
  rw [floquetMultiplier_eq_deriv hr,h.exp_test hd,eq_div_iff h.slopes.2.ne]
  exact ((hP.comp Q (h₂.sub_const (p.FL Q))).congr_of_eventuallyEq heq).unique
    (h₁.sub_const (p.FL Q))

/-- The complete shooting test on *every* high periodic image. -/
theorem high_multiplicity :
    ∀ᶠ p : Params in 𝓝 0, ∀ Γ : Orbit, IsPeriodicOrbit p.field Γ → 64 < Qmax Γ →
      p.root (Qmax Γ) ∧ p.openTurn (Qmax Γ) ∧
      limitCycleMultiplicity p.field Γ = zeroOrder p.f (Qmax Γ) ∧
      (IsLimitCycle p.field Γ ↔ IsolatedZero p.f (Qmax Γ)) ∧
      (∀ d : ℝ, d ≠ 0 → floquetMultiplier p.field Γ = Real.exp (p.D d (Qmax Γ) / d)) ∧
      (∀ d : ℝ, d ≠ 0 → (IsHyperbolic p.field Γ ↔ p.D d (Qmax Γ) ≠ 0)) := by
  filter_upwards [high_root,high_open] with p hr ho Γ hΓ hh
  have hz := (hr _ hΓ hh).1
  have h := ho _ hh hz
  have hQ : 1/2 < Qmax Γ := by linarith
  obtain ⟨hm,hi⟩ := h.order hQ hz.2.2 hΓ rfl
  have hf := fun (d : ℝ) (hd : d ≠ 0) => h.multiplier hQ hz.2.2 hΓ rfl hd
  refine ⟨hz,h,hm,hi,hf,fun d hd => ?_⟩
  rw [IsHyperbolic,hf d hd,Ne,Real.exp_eq_one_iff,div_eq_zero_iff,or_iff_left hd]

end Params
end CrossZero
