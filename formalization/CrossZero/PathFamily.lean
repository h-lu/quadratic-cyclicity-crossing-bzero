module

public import CrossZero.PaperWitness

@[expose] public section

/-! Choose the perturbation once for each sufficiently small positive h.
The same choice and a single shrinking error work on the whole interval
in B. Also read the order of every listed orbit from its actual returns. -/
noncomputable section
open Filter Set Topology
namespace CrossZero
namespace Transition

theorem Tracks.returns {F : ℝ → Params} {L : ℝ → Orbit} {I : Set ℝ}
    (d : Tracks F L I) {B : ℝ} (h : B ∈ I) :
    ReturnOrder (F B).field (L B) 1 := by
  have hr := returnOrder (d.simple _ h).1.1
  rw [d.weight h] at hr
  exact hr

theorem Diagram.returns {F : ℝ → Params} {L M U : ℝ → Orbit} {D : Orbit} {ρ ξ e i j : ℝ}
    (d : Diagram F ρ ξ e i j L M U D) :
    (∀ B ∈ Icc (-e) e, ReturnOrder (F B).field (L B) 1) ∧
    (∀ B ∈ Ico (-e) j, ReturnOrder (F B).field (M B) 1) ∧
    (∀ B ∈ Ioo i j, ReturnOrder (F B).field (U B) 1) ∧
    ReturnOrder (F j).field D 2 :=
  ⟨fun _ => d.inner.returns,fun _ => d.middle.returns,fun _ => d.outer.returns,d.contact.returns⟩

private lemma diagonal {ρ : ℝ} (hr : 0 < ρ) {P : ℝ → ℝ → Prop}
    (h : ∀ ξ ∈ Ioo 0 ρ, ∀ᶠ t in 𝓝[>] (0:ℝ), P t ξ) :
    ∃ ξ : ℝ → ℝ, Tendsto ξ (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ t in 𝓝[>] 0, ξ t ∈ Ioo 0 ρ ∧ P t (ξ t) := by
  classical
  let v (n : ℕ) := min (ρ/2) (1/((n:ℝ)+1))
  have hv (n : ℕ) : v n ∈ Ioo 0 ρ :=
    ⟨lt_min (half_pos hr) (by positivity),(min_le_left _ _).trans_lt (half_lt_self hr)⟩
  let m (t : ℝ) := ⌊t⁻¹⌋₊
  have hm : Tendsto m (𝓝[>] 0) atTop := tendsto_nat_floor_atTop.comp tendsto_inv_nhdsGT_zero
  let k (t : ℝ) := Nat.findGreatest (fun n => P t (v n)) (m t)
  have hk : Tendsto k (𝓝[>] 0) atTop := by
    refine tendsto_atTop.mpr fun n => ?_
    filter_upwards [h _ (hv n),hm.eventually (eventually_ge_atTop n)] with t ht ht'
    exact Nat.le_findGreatest ht' ht
  have ht : Tendsto v atTop (𝓝 0) :=
    squeeze_zero (fun n => (hv n).1.le) (fun n => min_le_right _ _)
      tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨fun t => v (k t),ht.comp hk,?_⟩
  filter_upwards [h _ (hv 0)] with t ht
  refine ⟨hv _,?_⟩
  change (fun n => P t (v n)) (Nat.findGreatest (fun n => P t (v n)) (m t))
  exact Nat.findGreatest_spec (P := fun n => P t (v n)) (Nat.zero_le (m t)) ht

end Transition

open Transition

theorem theorem3_orbits :
    ∃ ρ > 0, ∃ a ∈ Ioc (0:ℝ) (1/16), ∃ C > (0:ℝ), ∃ δ i j ξ : ℝ → ℝ,
      Tendsto (fun h => (-(h^2),h,-(11/10)*h,δ h)) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto i (𝓝[>] 0) (𝓝 0) ∧ Tendsto j (𝓝[>] 0) (𝓝 0) ∧
      Tendsto ξ (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ h in 𝓝[>] 0, δ h ∈ Ioo 0 (C*h^2) ∧ ξ h ∈ Ioo 0 ρ ∧
        Physical ρ (ξ h) h (δ h) (h^2*a) (i h) (j h) := by
  classical
  obtain ⟨ρ,hr,a,ha,C,hC,h⟩ := theorem3_path
  obtain ⟨ξ,hξ,hp⟩ := Transition.diagonal hr h
  let P (t : ℝ) (p : ℝ × ℝ × ℝ) := p.1 ∈ Ioo 0 (C*t^2) ∧
    Physical ρ (ξ t) t p.1 (t^2*a) p.2.1 p.2.2
  let w (t : ℝ) := Classical.epsilon (P t)
  have hw : ∀ᶠ t in 𝓝[>] 0, P t (w t) := by
    filter_upwards [hp] with t ht
    obtain ⟨δ,hd,i,j,hij⟩ := ht.2
    exact Classical.epsilon_spec (show ∃ p, P t p from ⟨(δ,i,j),hd,hij⟩)
  have ht : Tendsto (fun h => h) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have ht₂ : Tendsto (fun h => h^2) (𝓝[>] (0:ℝ)) (𝓝 0) := by simpa using ht.pow 2
  have hδ : Tendsto (fun t => (w t).1) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero' (hw.mono fun _ u => u.1.1.le) (hw.mono fun _ u => u.1.2.le) ?_
    simpa using ht₂.const_mul C
  have he : Tendsto (fun t => t^2*a) (𝓝[>] 0) (𝓝 0) := by simpa using ht₂.mul_const a
  have hb : ∀ᶠ t in 𝓝[>] 0,
      (w t).2.1 ∈ Ioo (-(t^2*a)) 0 ∧ (w t).2.2 ∈ Ioo 0 (t^2*a) := by
    filter_upwards [hw] with t u
    obtain ⟨L,M,U,D,S,z,d,_⟩ := u.2.2
    exact ⟨d.birth,d.fold⟩
  refine ⟨ρ,hr,a,ha,C,hC,fun t => (w t).1,fun t => (w t).2.1,fun t => (w t).2.2,ξ,
    ?_,?_,?_,hξ,?_⟩
  · have hk : Tendsto (fun t => -(t^2)) (𝓝[>] (0:ℝ)) (𝓝 0) := by simpa using ht₂.neg
    have hu : Tendsto (fun t => -(11/10)*t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa only [mul_zero] using ht.const_mul (-(11/10:ℝ))
    exact hk.prodMk_nhds (ht.prodMk_nhds (hu.prodMk_nhds hδ))
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using he.neg)
      tendsto_const_nhds (hb.mono fun _ u => u.1.1.le) (hb.mono fun _ u => u.1.2.le)
  · exact squeeze_zero' (hb.mono fun _ u => u.2.1.le) (hb.mono fun _ u => u.2.2.le) he
  filter_upwards [hw,hp] with t u v
  exact ⟨u.1,v.1,u.2⟩

end CrossZero
