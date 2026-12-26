module

public import CrossZero.Transport

@[expose] public section

/-! Liouville's formula between two moving points of an actual
oriented passage. The factor is the integral of the divergence
on the very trajectory entering the statement. -/

noncomputable section
open Set Filter Topology
namespace CrossZero

variable {X : QuadField} {γ : ℝ → Plane} {x y : ℝ → Plane} {τ : ℝ → ℝ}
    {s τ' : ℝ} {x' y' : Plane}

theorem Segment.det (h : Segment X γ (τ s)) (hT : 0 < τ s)
    (hz : γ 0 = x s) (hw : γ (τ s) = y s)
    (hx : HasDerivAt x x' s) (hy : HasDerivAt y y' s) (ht : HasDerivAt τ τ' s)
    (hv : ∀ᶠ r in 𝓝 s, ∃ u, Segment X u (τ r) ∧ u 0 = x r ∧ u (τ r) = y r) :
    det2 (X.eval (y s)) y' =
      Real.exp (∫ t in (0:ℝ)..τ s, X.div (γ t)) * det2 (X.eval (x s)) x' := by
  obtain ⟨a,b,ha,hb,u,Φ,hu,hΦ⟩ := h.flow hT hz
  have he := (hΦ _ (right_mem_Icc.mpr hT.le)).trans hw
  have hxo : Tendsto (fun r => (X,x r)) (𝓝 s) (𝓝 (X,x s)) :=
    tendsto_const_nhds.prodMk_nhds hx.continuousAt.tendsto
  have heq : y =ᶠ[𝓝 s] (fun r => Φ.flow (X,x r) (τ r)) := by
    filter_upwards [hv,hxo.eventually Φ.flow_zero,hxo.eventually Φ.flow_hasDerivAt,
      ht.continuousAt.eventually (Ioo_mem_nhds hT hb)] with r hr h0 hd hr'
    obtain ⟨η,hη,hη₀,hη₁⟩ := hr
    have hseg : Segment X (Φ.flow (X,x r)) (τ r) :=
      fun t hi => hd t ⟨ha.trans_le hi.1,hi.2.trans_lt hr'.2⟩
    exact hη₁.symm.trans (hη.unique hseg (hη₀.trans h0.symm)
      (right_mem_Icc.mpr hr'.1.le) (right_mem_Icc.mpr hr'.1.le))
  have hd := (Φ.moving_deriv rfl rfl ⟨ha.trans hT,hb⟩ hx ht).congr_of_eventuallyEq heq
  have he' := hd.unique hy
  have htan := Φ.tangent ha hT hb
  rw [he] at he' htan
  have hint : (∫ t in (0:ℝ)..τ s, X.div (u t)) = ∫ t in (0:ℝ)..τ s, X.div (γ t) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hT.le]
    exact fun t hi => congrArg X.div (hu _ hi)
  rw [← he']
  calc
    _ = det2 (X.eval (y s)) (Φ.transport (τ s) x') := by
      simp only [det2_apply,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
      ring
    _ = _ := by
      rw [← htan,det2_map_eq_det2_mul]
      have hl := Φ.flow_liouville (τ s) ⟨(ha.trans hT).le,hb.le⟩
      rw [hint] at hl
      exact congrArg (· * det2 (X.eval (x s)) x') hl

theorem FirstHit.det {S : Plane → Prop}
    (hv : ∀ᶠ r in 𝓝 s, FirstHit X (x r) S (τ r) (y r))
    (hx : HasDerivAt x x' s) (hy : HasDerivAt y y' s) (ht : HasDerivAt τ τ' s) :
    ∃ γ, Segment X γ (τ s) ∧ γ 0 = x s ∧ γ (τ s) = y s ∧
      (∀ t ∈ Ioo 0 (τ s), ¬S (γ t)) ∧
      det2 (X.eval (y s)) y' =
        Real.exp (∫ t in (0:ℝ)..τ s, X.div (γ t)) * det2 (X.eval (x s)) x' := by
  obtain ⟨hT,_,γ,hd,hz,hw,hn⟩ := hv.self_of_nhds
  refine ⟨γ,hd,hz,hw,hn,hd.det hT hz hw hx hy ht ?_⟩
  filter_upwards [hv] with r hr
  obtain ⟨_,_,η,hη,hη₀,hη₁,_⟩ := hr
  exact ⟨η,hη,hη₀,hη₁⟩

end CrossZero
