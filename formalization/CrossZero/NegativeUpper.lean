module

public import CrossZero.CriticalCount
public import CrossZero.FixedReduction

@[expose] public section

/-! The sharp fixed negative bound with full multiplicities, in all
twelve coefficients of the quadratic vector field. -/
noncomputable section
open Set Filter Topology Metric
namespace CrossZero

theorem negative_upper_tube :
    ∀ᶠ B in 𝓝[<] (0:ℝ), ∃ ρ > 0, ∀ᶠ X in 𝓝 (X_B B), N X (boundary B) ρ ≤ 2 := by
  have h0 := captureRadius_pos (M := 256) (by norm_num)
  refine eventually_nhdsWithin_iff.mpr ?_
  filter_upwards [eventually_base Saddle.tube_oriented,eventually_base Params.eventually_small,
    boundary_tube h0,lt_mem_nhds (show -(1:ℝ)/64 < 0 by norm_num)] with B hc hs ht hb hneg
  have hB : B < 0 := hneg
  have hl : -(1:ℝ)/64 < B := hb
  let d := -2*B
  have hd : Power.Negative.small d := ⟨by unfold d; linarith,by unfold d; linarith⟩
  have hr : Saddle.ref d = base B := by unfold Saddle.ref d; ring_nf
  have hg : boundary B = chain (d/2) := by
    rw [boundary,ite_eq_left hB,show d/2 = -B by unfold d; ring]
  obtain ⟨ε,hε,ho⟩ := Saddle.oriented_negative hd
  obtain ⟨r,hr',hu⟩ := Saddle.localize_turn d hε
  rw [hr] at ho hu
  let R := min r (captureRadius 256/2)
  have hR : 0 < R := lt_min hr' (half_pos h0)
  have h : ∀ᶠ p in 𝓝 (base B), N p.field (boundary B) R ≤ 2 := by
    filter_upwards [hc,hs,ho,hu] with p hc' hs' ho' hu'
    apply hc' (ball (Power.Negative.top d) ε) (convex_ball _ _).ordConnected ho'
    intro Γ hΓ hΓ'
    have hH := ht Γ (by
      intro w hw
      change infDist w (boundary B) < captureRadius 256/2
      exact lt_of_lt_of_le (hΓ' hw) (min_le_right r _))
    obtain ⟨_,Q,hQ,hz,_⟩ := capture (by norm_num : (0:ℝ) ≤ 256) hs' hΓ hH
    have hm : 256 < Qmax Γ := hΓ.above_iff.mp ⟨_,hz,by rwa [q_upperTurn]⟩
    refine ⟨hm,hu' (Qmax Γ) hm ?_⟩
    rw [hg] at hΓ'
    exact lt_of_lt_of_le (hΓ' (mem_image_of_mem _ (hΓ.upper_mem rfl))) (min_le_left r (captureRadius 256/2))
  obtain ⟨p,hp,hc'⟩ := chart_count_transport (hB.trans zero_lt_one) hR
  refine ⟨R/2,half_pos hR,?_⟩
  filter_upwards [hp.eventually h,hc'] with X hx he
  exact (he _).1.trans hx

theorem negative_upper : ∀ᶠ B in 𝓝[<] (0:ℝ), cyclicity B ≤ 2 := by
  filter_upwards [negative_upper_tube] with B h
  obtain ⟨ρ,hρ,h⟩ := h
  exact cyclicity_le_of_eventually hρ h

theorem fixed_negative :
    ∀ᶠ B in 𝓝[<] (0:ℝ), cyclicity B = 2 ∧ SharpAt B 2 := by
  filter_upwards [negative_upper,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (show (-1:ℝ)/64 < 0 by norm_num))] with B h hB hl
  have he := negative_sharp (show -1/64 ≤ B from le_of_lt hl) hB
  exact ⟨le_antisymm h (by simpa using he.le_cyclicity),he⟩

theorem theorem1_iff_uniform_upper : Theorem1 ↔ UniformUpper :=
  theorem1_iff.trans (and_iff_left negative_upper)

end CrossZero
