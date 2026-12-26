module

public import CrossZero.PathArrangement

@[expose] public section

attribute [local instance 2000] CrossZero.QuadField.toEuclid._proof_2 CrossZero.UniformUpper._proof_1 CrossZero.Transition.μ._proof_1 CrossZero.Transition.μ._proof_2

/-! Explicit strengthened form of Theorem 3. For each fixed accuracy
and every sufficiently small h, the width in B is proportional to h².
The coefficient b is exactly −11h/10. -/
noncomputable section
open Filter Set Topology
namespace CrossZero.Transition

def Physical (ρ ξ h δ e i j : ℝ) :=
  (∀ B, Y B (-h^2) h (-(11/10)*h) δ - X_B B = Y 0 (-h^2) h (-(11/10)*h) δ - X_B 0) ∧
  ∃ L M U D S z, Scenario (sweep h δ) ρ ξ e i j L M U D S z ∧
    Arrangement e i j L M U D S ∧
    (∀ B ∈ Icc (-e) i, N (sweep h δ B).field H ρ = 2) ∧
    (∀ B ∈ Ioo i j, N (sweep h δ B).field H ρ = 3) ∧
    N (sweep h δ j).field H ρ = 3 ∧
    (∀ B ∈ Ioc j e, N (sweep h δ B).field H ρ = 1)

end CrossZero.Transition

namespace CrossZero
open Transition

theorem theorem3_path :
    ∃ ρ > 0, ∃ a ∈ Ioc (0:ℝ) (1/16), ∃ C > (0:ℝ), ∀ ξ ∈ Ioo 0 ρ,
      ∀ᶠ h in 𝓝[>] (0:ℝ), ∃ δ ∈ Ioo 0 (C*h^2), ∃ i j, Physical ρ ξ h δ (h^2*a) i j := by
  obtain ⟨P,hl,hj⟩ := outlets
  obtain ⟨A,η,s,a,M,ε,ha,hb,_,ht⟩ := P.tubes
  refine ⟨captureRadius 64,captureRadius_pos (by norm_num),a,⟨ha,hb⟩,(P.c^2)⁻¹,
    inv_pos.mpr (sq_pos_of_pos P.pos),fun ξ hξ => ?_⟩
  have hc : Tendsto (fun h => h/P.c) (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds).div_const P.c
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact div_pos hh P.pos
  have hu := (ht ξ hξ.1).and ((Setup.prepared hl hj).and (params_near P.c positioned_near))
  filter_upwards [hc.eventually hu] with h hh
  obtain ⟨⟨δ,i,j,m,b⟩,hp,hv⟩ := hh
  let r := h/P.c
  have hr : P.c*r = h := mul_div_cancel₀ _ P.pos.ne'
  have hx (B : ℝ) (hB : |B| ≤ (P.c*r)^2*a) : Positioned (sweep (P.c*r) δ B) := by
    rw [← b.restore B]
    exact hv _ δ ((rescale_bound b.positive_factor hB).trans hb) b.chosen'
  obtain ⟨L,M',U,D,S,z,d⟩ := b.scenario (fun g hg => hp _ _ (hg.trans hb) b.chosen') hξ.2
  refine ⟨δ,⟨b.chosen.1,?_⟩,?_⟩
  · rw [inv_mul_eq_div,← div_pow]
    exact b.chosen.2
  rw [← hr]
  exact ⟨_,_,sweep_exact _ _,L,M',U,D,S,z,d,d.arrangement hξ.2.le hx,
    fun _ => d.left_count,fun _ => d.centre_count,d.fold_count,fun _ => d.right_count⟩

end CrossZero
