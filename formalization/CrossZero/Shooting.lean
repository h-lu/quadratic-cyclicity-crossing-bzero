module

public import CrossZero.Arrival

@[expose] public section

/-! Exact zero set of the shooting difference, on the true domain.
This part concerns periodic images, before testing isolation. -/

noncomputable section
open Filter Set Topology
namespace CrossZero

variable {p : Params} {Γ : Orbit} {Q : ℝ}

lemma speed_upperTurn (δ : ℝ) (hQ : Q ≠ 0) : speed δ (upperTurn δ Q) = 0 := by
  rw [speed,q_upperTurn]
  exact (congrArg (· + δ) (div_mul_cancel₀ (-δ) hQ)).trans (neg_add_cancel δ)

lemma Params.eval_turn (p : Params) (hQ : Q ≠ 0) :
    p.field.eval (upperTurn p.δ Q) = (p.Gq Q,0) := by
  apply Prod.ext
  · simpa only [q_upperTurn] using p.on_turn (by rwa [q_upperTurn]) (speed_upperTurn p.δ hQ)
  · rw [Params.field,Y_eval]
    exact speed_upperTurn p.δ hQ

lemma IsPeriodicOrbit.upper_mem (h : IsPeriodicOrbit p.field Γ) (he : Qmax Γ = Q) :
    upperTurn p.δ Q ∈ Γ := by
  obtain ⟨z,hz,he',hm⟩ := h.max_spec
  rw [← he,← he',← eq_upperTurn h hz hm]
  exact hz

lemma IsPeriodicOrbit.q_pos_of_high (h : IsPeriodicOrbit p.field Γ) (hh : Above Γ 0) :
    ∀ z ∈ Γ, 0 < q z := by
  obtain ⟨z,hz,he⟩ := hh
  exact (q_sign h).resolve_right fun hn => he.not_ge (hn _ hz).le

lemma IsPeriodicOrbit.regular_max (h : IsPeriodicOrbit p.field Γ) (hh : 0 < Qmax Γ) :
    p.regular (Qmax Γ) := by
  obtain ⟨z,hz,he,hm⟩ := h.max_spec
  have hp := h.q_pos_of_high (h.above_iff.mpr hh)
  have hn := (regular_abs_turn h hz (fun w hw => by
    rw [abs_of_pos (hp _ hw),abs_of_pos (hp _ hz)]
    exact hm hw)).2
  refine ⟨hh,?_⟩
  change (p.field.eval z).1 < 0 at hn
  rw [eq_upperTurn h hz hm,he,p.eval_turn hh.ne'] at hn
  exact hn

lemma IsPeriodicOrbit.max_of_regular (h : IsPeriodicOrbit p.field Γ)
    (hr : p.regular Q) (hz : upperTurn p.δ Q ∈ Γ) : Qmax Γ = Q := by
  have hp : 0 < q (upperTurn p.δ Q) := by rw [q_upperTurn]; exact hr.1
  have hpos := h.q_pos_of_high ⟨_,hz,hp⟩
  rcases turn_extreme h hpos hz (speed_upperTurn _ hr.1.ne') with hmax | hmin
  · obtain ⟨w,hw,he,hm⟩ := h.max_spec
    exact he.symm.trans ((le_antisymm (hmax hw) (hm hz)).trans (q_upperTurn _ _))
  · have hv := lower_turn_regular h hz hp hmin
    change 0 < (p.field.eval (upperTurn p.δ Q)).1 at hv
    rw [p.eval_turn hr.1.ne'] at hv
    exact (hr.2.not_ge hv.le).elim

lemma IsPeriodicOrbit.eq_of_max (h : IsPeriodicOrbit p.field Γ) {Γ' : Orbit}
    (h' : IsPeriodicOrbit p.field Γ') (he : Qmax Γ = Qmax Γ') : Γ = Γ' :=
  orbit_eq_of_mem h h' (h.upper_mem he) (h'.upper_mem rfl)

namespace Params

def root (p : Params) (Q : ℝ) : Prop := p.regular Q ∧ p.passes Q ∧ p.f Q = 0

lemma root.periodic (hr : p.root Q) (hQ : 1/2 ≤ Q) :
    ∃! Γ, IsPeriodicOrbit p.field Γ ∧ Qmax Γ = Q := by
  obtain ⟨hl,hr'⟩ := hr.2.1.hits
  have he : p.FR Q = p.FL Q := (sub_eq_zero.mp hr.2.2).symm
  rw [he] at hr'
  have hne : upperTurn p.δ Q ≠ (0,p.FL Q - 1) := by
    intro e
    have ht := hl.2.1.2
    rw [← e,q_upperTurn] at ht
    exact ht.not_ge hQ
  obtain ⟨Γ,hΓ,hu,_⟩ := hl.close hr' hne
  have heq := hΓ.max_of_regular hr.1 hu
  exact ⟨Γ,⟨hΓ,heq⟩,fun _ h => h.1.eq_of_max hΓ (h.2.trans heq.symm)⟩

/-- Every high periodic image is an actual regular shooting root.
After closing, both passages avoid even the endpoint of the section
before arrival. The two elapsed times add to the *minimal* period. -/
theorem high_root :
    ∀ᶠ p : Params in 𝓝 0, ∀ Γ : Orbit, IsPeriodicOrbit p.field Γ → 64 < Qmax Γ →
      p.root (Qmax Γ) ∧ p.clearPasses (Qmax Γ) ∧
      ∃ γ, IsMinimalPeriodParam p.field Γ γ
        ((p.shot 1 (Qmax Γ)).1 + (p.shot (-1) (Qmax Γ)).1) ∧
        γ 0 = upperTurn p.δ (Qmax Γ) := by
  filter_upwards [bottom_unique] with p hb Γ hΓ hh
  obtain ⟨hu,he⟩ := hb Γ hΓ (hΓ.above_iff.mpr hh)
  obtain ⟨γ,T,hz,hγ⟩ := exists_isMinimalPeriodParam hΓ _ (hΓ.upper_mem rfl)
  have hne : ¬ClosedBottom (γ 0) := by
    intro h
    have hv := h.2
    rw [hz,q_upperTurn] at hv
    linarith
  obtain ⟨hl,hr,heq,ht⟩ := hγ.clear_pair hne hu he
  rw [hz] at hl hr heq ht
  have hc : p.clearPasses (Qmax Γ) := ⟨hl,hr⟩
  refine ⟨⟨hΓ.regular_max (by linarith),hc.passes,?_⟩,hc,γ,?_,hz⟩
  · unfold f FL FR arrival shot
    rw [one_smul,heq,sub_self]
  · unfold shot
    rwa [one_smul,ht]

theorem root_iff :
    ∀ᶠ p : Params in 𝓝 0, ∀ Q : ℝ, 64 < Q →
      (p.root Q ↔ ∃! Γ, IsPeriodicOrbit p.field Γ ∧ Qmax Γ = Q) := by
  filter_upwards [high_root] with p hp Q hQ
  refine ⟨fun h => h.periodic (by linarith),?_⟩
  rintro ⟨Γ,⟨hΓ,rfl⟩,_⟩
  exact (hp Γ hΓ hQ).1

theorem root_clear :
    ∀ᶠ p : Params in 𝓝 0, ∀ Q : ℝ, 64 < Q → p.root Q → p.clearPasses Q := by
  filter_upwards [high_root] with p hp Q hQ hr
  obtain ⟨Γ,⟨hΓ,rfl⟩,_⟩ := hr.periodic (by linarith)
  exact (hp Γ hΓ hQ).2.1

end Params
end CrossZero
