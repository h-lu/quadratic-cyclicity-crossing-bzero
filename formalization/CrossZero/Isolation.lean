module

public import CrossZero.Order

@[expose] public section

/-! Transport of isolation, distinct from transport of zero order. -/

noncomputable section
open Filter Set Topology
namespace CrossZero

variable {f g φ P τ : ℝ → ℝ} {x : ℝ}

lemma isolatedZero_shift (f : ℝ → ℝ) (x : ℝ) :
    IsolatedZero (fun t => f (x+t)) 0 ↔ IsolatedZero f x := by
  have he : map (fun t => x+t) (𝓝 0) = 𝓝 x := by
    have hd : HasStrictDerivAt (fun t => x+t) 1 (0:ℝ) := by
      exact (show ContDiffAt ℝ 1 (fun t => x+t) (0:ℝ) by fun_prop).hasStrictDerivAt
        ((hasDerivAt_id' _).const_add x) one_ne_zero
    simpa only [add_zero] using hd.map_nhds_eq one_ne_zero
  unfold IsolatedZero
  conv_rhs => rw [← he,eventually_map]
  simp only [add_eq_left]

lemma isolatedZero_reparam (hφ : SmoothNear φ 0) (h0 : φ 0 = 0) (hd : deriv φ 0 ≠ 0)
    (he : f =ᶠ[𝓝 0] g ∘ φ) : IsolatedZero f 0 ↔ IsolatedZero g 0 := by
  obtain ⟨hm,_,_,hz⟩ := hφ.bounds h0 hd
  unfold IsolatedZero
  conv_rhs => rw [← hm,eventually_map]
  constructor
  · intro h
    filter_upwards [h,he,hz] with t ht hte htz
    rw [hte,Function.comp_apply] at ht
    exact ht.trans htz.symm
  · intro h
    filter_upwards [h,he,hz] with t ht hte htz
    rw [hte,Function.comp_apply]
    exact ht.trans htz

variable {X : QuadField} {Γ : Orbit} {z n : Plane} {T δ : ℝ}

lemma IsFirstReturnMap.isolated_iff (h : IsFirstReturnMap X Γ z n T P τ δ) :
    IsLimitCycle X Γ ↔ IsolatedZero (fun t => P t - t) 0 := by
  rw [isLimitCycle_iff_returnMap_isolated h]
  constructor
  · rintro ⟨r,hr,he⟩
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hr.1) hr.1] with t ht
    rw [sub_eq_zero]
    exact ⟨fun e => by_contra fun hn => he _ ht hn e,fun e => by rw [e,h.zero]⟩
  · intro he
    obtain ⟨r,hr,hr'⟩ := Metric.eventually_nhds_iff.mp he
    refine ⟨min r δ,⟨lt_min hr h.radius,min_le_right _ _⟩,?_⟩
    intro t ht hne e
    have hlt : dist t 0 < r := by
      rw [Real.dist_eq,sub_zero]
      exact (abs_lt.mpr ht).trans_le (min_le_left _ _)
    exact hne ((hr' hlt).mp (sub_eq_zero.mpr e))

lemma IsFirstReturnMap.smoothNear_displacement (h : IsFirstReturnMap X Γ z n T P τ δ) :
    SmoothNear (fun s => P s - s) 0 := by
  filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr h.radius) h.radius] with s hs
  exact (h.2.2.2.2.1.contDiffAt (isOpen_Ioo.mem_nhds hs)).sub contDiffAt_id

theorem IsFirstReturnMap.transport_order (h : IsFirstReturnMap X Γ z n T P τ δ)
    (hf : SmoothNear f x) (hφ : SmoothNear φ 0) (h0 : φ 0 = 0) (hd : deriv φ 0 ≠ 0)
    (he : ∀ᶠ t in 𝓝 0, f (x+t) = P (φ t) - φ t) :
    limitCycleMultiplicity X Γ = zeroOrder f x ∧ (IsLimitCycle X Γ ↔ IsolatedZero f x) := by
  have heq : (fun t => f (x+t)) =ᶠ[𝓝 0] (fun s => P s - s) ∘ φ := he
  rw [limitCycleMultiplicity_eq_returnMultiplicity h,h.isolated_iff,← zeroOrder_shift f x,
    ← isolatedZero_shift f x]
  exact ⟨(zeroOrder_reparam hf.shift h.smoothNear_displacement hφ h0 hd heq).symm,
    (isolatedZero_reparam hφ h0 hd heq).symm⟩

end CrossZero
