module

public import CrossZero.ClosingCount
public import FourCycles.PhysicalFlights
public import FourCycles.SelectionProof
public import FourCycles.SignedReduction

@[expose] public section

/-! The coefficient and orbit translations are ported from
Haibo Lu's I41/Nest.lean, lines 13–42, with authorisation. See
REUSE.md for the proof source and the licence of FourCycles.
The cardinal bound refers to distinct isolated images only. -/
noncomputable section
open Set Filter Topology
namespace CrossZero

def asField (F : QuadField) : FourCycles.Field :=
  ⟨⟨F.p20,F.p11,F.p02,F.p10,F.p01,F.p00⟩,
   ⟨F.q20,F.q11,F.q02,F.q10,F.q01,F.q00⟩⟩

theorem asField_eval (F : QuadField) : (asField F).eval = F.eval := by
  funext z
  ext <;> simp only [asField, FourCycles.Field.eval, FourCycles.Poly.eval, QuadField.eval] <;> ring

theorem asField_periodic {F : QuadField} {Γ : Orbit} :
    (asField F).PeriodicOrbit Γ ↔ IsPeriodicOrbit F Γ := by
  constructor
  · rintro ⟨z, hode, ⟨s,t,hst⟩, ⟨T,hT,hper⟩, rfl⟩
    rw [FourCycles.Field.Solution, asField_eval] at hode
    refine ⟨z,T,hT,hode,hper,rfl,?_⟩
    by_contra! h
    exact hst ((h s).trans (h t).symm)
  · rintro ⟨z,T,hT,hode,hper,rfl,t,ht⟩
    refine ⟨z,?_,⟨t,0,ht⟩,⟨T,hT,hper⟩,rfl⟩
    rwa [FourCycles.Field.Solution, asField_eval]

theorem asField_limit {F : QuadField} {Γ : Orbit} :
    Γ ∈ (asField F).cycles ↔ IsLimitCycle F Γ := by
  constructor
  · rintro ⟨hp,U,ho,hs,hiso⟩
    exact ⟨asField_periodic.mp hp,U,ho.mem_nhdsSet.mpr hs,
      fun Γ' hp' hs' => hiso Γ' (asField_periodic.mpr hp') hs'⟩
  · rintro ⟨hp,W,hW,hiso⟩
    obtain ⟨U,ho,hs,hu⟩ := mem_nhdsSet_iff_exists.mp hW
    exact ⟨asField_periodic.mpr hp,U,ho,hs,
      fun Γ' hp' hs' => hiso Γ' (asField_periodic.mp hp') (hs'.trans hu)⟩

theorem single_nest (F : QuadField) (a : Plane) : ((asField F).nest a).encard ≤ 3 :=
  FourCycles.one_nest FourCycles.reduction_by_discriminant FourCycles.selection
    FourCycles.single_orbit (asField F) a

def geometricCount (F : QuadField) (P : Orbit → Prop) : ℕ∞ :=
  {Γ | IsLimitCycle F Γ ∧ P Γ}.encard

theorem geometricCount_mono {P Q : Orbit → Prop} {F : QuadField}
    (h : ∀ Γ, IsLimitCycle F Γ → P Γ → Q Γ) : geometricCount F P ≤ geometricCount F Q :=
  encard_mono fun Γ hΓ => ⟨hΓ.1,h Γ hΓ.1 hΓ.2⟩

namespace Params

theorem high_geometric :
    ∀ᶠ p : Params in 𝓝 0, geometricCount p.field (fun Γ => 64 < Qmax Γ) ≤ 3 := by
  filter_upwards [surrounds_centre] with p hp
  refine le_trans (encard_mono ?_) (single_nest p.field p.centralEq)
  intro Γ hΓ
  exact ⟨asField_limit.mpr hΓ.1, by rw [asField_eval]; exact hp.1,
    hp.2 Γ hΓ.1.1 (hΓ.1.1.above_iff.mpr hΓ.2)⟩

theorem tube_geometric :
    ∀ᶠ p : Params in 𝓝 0, geometricCount p.field (InTube H (captureRadius 64)) ≤ 3 := by
  filter_upwards [eventually_small,high_geometric] with p hs hg
  refine le_trans (geometricCount_mono ?_) hg
  intro Γ hΓ ht
  obtain ⟨_,Q,hQ,hz,_⟩ := capture (M := 64) (by norm_num) hs hΓ.1 ht
  exact hΓ.1.above_iff.mp ⟨_,hz,by rwa [q_upperTurn]⟩

end Params
end CrossZero
