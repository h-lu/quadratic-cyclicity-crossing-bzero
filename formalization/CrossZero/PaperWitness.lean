module

public import CrossZero.ReturnCount
public import CrossZero.PathPhysical
public import CrossZero.CuspPhysical

@[expose] public section

/-! Read back the principal results in terms of entire periodic images
and their first returns, including the double and triple weights. -/
noncomputable section
open Filter Set Topology Metric
namespace CrossZero
variable {X : QuadField} {Γ : Orbit} {G : Graphic} {m : ℕ} {ρ ε : ℝ} {γ : Fin m → Orbit}

theorem Transition.Nondegenerate.returns {F : ℝ → Params} {B : ℝ}
    (h : Nondegenerate F B Γ) : ReturnOrder (F B).field Γ 2 :=
  h.2.1 ▸ returnOrder h.1.1

theorem Cusp.Cycle.returns {x y : Mixed.Space} (h : Cycle x y) :
    ReturnOrder (Mixed.chosen x y.1 y.2.1).field (Cusp.imageAt x y).2 3 := by
  have hr := returnOrder h.1.1
  rw [h.2.1] at hr
  exact hr

/-- Every three-cycle family of Theorem 4 eventually exhausts a single
uniform tube. No simplicity assumption is imposed on the input family. -/
theorem theorem4_orbits :
    ∃ ρ > 0, ∀ {ι : Type*} {F : Filter ι} {D : ι → ℝ} {Y : ι → QuadField}
      {Γ : ι → Fin 3 → Orbit}, Distance.Family F D Y Γ →
      ∀ᶠ i in F, CompleteList (Y i) H ρ 3 (Γ i) := by
  obtain ⟨r,hr,a,ha,hu⟩ := uniform_upper
  refine ⟨r,hr,?_⟩
  intro ι F D Y Γ hf
  filter_upwards [hf.cycles,hf.in_tube hr,hf.field.eventually (ball_mem_nhds _ ha)]
    with i hi he hx
  exact full_weight (by simpa using hu (Y i) (by rwa [dist_eq_norm] at hx))
    hi.1 (fun j => ⟨hi.2 j,he j⟩)

namespace Radius
variable {fixed : Bool} {D e R : ℝ}

def Winner (fixed : Bool) (ρ D e R : ℝ) :=
  let m : ℕ := if e ≤ R then 2 else 3
  ∃ Y, eligible fixed D Y ∧ ‖Y-X_B (-D)‖ ≤ e ∧ ∃ γ, CompleteList Y H ρ m γ

lemma Threshold.winner (h : Threshold fixed ρ D e R) : Winner fixed ρ D e R := by
  obtain ⟨Y,hy,hd,hg,hn⟩ := h.2
  obtain ⟨γ,hγ,_⟩ := hg.list nonempty_hemicycle isCompact_hemicycle le_rfl hn.le
  exact ⟨Y,hy,hd,γ,hγ⟩

end Radius

open Radius

theorem theorem25_orbits :
    ∃ r > 0, ∀ ρ ∈ Ioc 0 r, ∃ η > 0, ∀ D ∈ Ioo 0 η,
      ∀ e ∈ Ioo 0 η, Winner true ρ D e (Rfix D) ∧ Winner false ρ D e (Rall D) := by
  obtain ⟨r,hr,ht⟩ := exact_radii
  refine ⟨r,hr,fun ρ hρ => ?_⟩
  obtain ⟨η,hη,h⟩ := ht ρ hρ
  refine ⟨η,hη,fun D hD e he => ?_⟩
  obtain ⟨hf,ha⟩ := (h D hD).2.2 e he
  exact ⟨hf.winner,ha.winner⟩

/-- The six theorem environments of the frozen paper, in paper order. -/
theorem main_theorems.{u} :
    Theorem1 ∧ Theorem2 ∧ Theorem3 ∧ Theorem4.{u} ∧ Theorem21 ∧ Theorem25 :=
  ⟨theorem1,theorem2,theorem3,theorem4,theorem21,theorem25⟩

end CrossZero
