module

public import CrossZero.ArcSections

@[expose] public section

attribute [local instance 2000] CrossZero.QuadField.toEuclid._proof_2

/-! The bottom transversal in Lemma 5 is crossed just once.
The two time intervals also give quantitative coverage of the graphic. -/

noncomputable section
open Filter Set Topology
namespace CrossZero

def Bottom (z : Plane) : Prop := z.1 = 0 ∧ q z < 1/2

namespace Params

variable {p : Params} {Γ : Orbit} {γ : ℝ → Plane} {T m R : ℝ}

/-- On the closed bottom section x increases strictly at a hit.
This only needs a bound on k, and applies up to q=1/2. -/
lemma bottom_velocity (hk : p.k ≤ 1/16) {z : Plane}
    (hx : z.1 = 0) (hq : q z ∈ Icc 0 (1/2)) : 0 < (p.field.eval z).1 := by
  rw [field,Y_eval]
  simp only [hx,mul_zero,add_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true]
  nlinarith [hq.1,hq.2,mul_le_mul_of_nonneg_right hk (sq_nonneg (q z))]

/-- For a horizontal level in the window of the escape estimate, both
hits are outside the central box. -/
theorem level_arcs (hR : 1 ≤ R) :
    ∀ᶠ p : Params in 𝓝 0, ∀ Γ : Orbit, IsPeriodicOrbit p.field Γ →
      (∃ z ∈ Γ, 16*R^2 < q z) →
      ∀ γ T m, UpperStart p Γ γ T m → ∀ a ∈ Icc (1/R) R,
      ∃ l ∈ Ioo 0 m, ∃ r ∈ Ioo m T,
        q (γ l) = a ∧ q (γ r) = a ∧ (γ l).1 < -R ∧ R < (γ r).1 ∧
        (∀ t ∈ Icc 0 T, q (γ t) ≤ a ↔ t ∈ Icc l r) ∧
        (∀ t ∈ Icc (r-T) l, a ≤ q (γ t)) := by
  filter_upwards [escape hR] with p he Γ hΓ hh γ T m h a ha
  obtain ⟨_,⟨u,hu,hlo⟩,hs⟩ := he Γ hΓ hh
  obtain ⟨w,hw,hhi⟩ := hh
  have hlo' := (h.extrema.1 hu).trans_lt (hlo.trans_le ha.1)
  have hhi' := ha.2.trans_lt ((show R < 16*R^2 by nlinarith).trans (hhi.trans_le (h.extrema.2 hw)))
  obtain ⟨l,hl,r,hr,hlq,hrq,hlv,hrv,h₁,h₂⟩ := h.times hlo' hhi'
  refine ⟨l,hl,r,hr,hlq,hrq,?_,?_,h₁,h₂⟩
  · exact ((hs _ (h.1.mem l) (hlq.symm ▸ ha)).resolve_right fun e => hlv.not_ge e.1.le).2
  · exact ((hs _ (h.1.mem r) (hrq.symm ▸ ha)).resolve_left fun e => hrv.not_ge e.1.le).2

theorem bottom_span (hR : 1 ≤ R) :
    ∀ᶠ p : Params in 𝓝 0, ∀ Γ : Orbit, IsPeriodicOrbit p.field Γ →
      (∃ z ∈ Γ, 16*R^2 < q z) → ∀ x : ℝ, |x| ≤ R →
        ∃ z ∈ Γ, z.1 = x ∧ 0 < q z ∧ q z ≤ 1/R := by
  have hR0 : 0 < R := by linarith
  have hv : 1/R ≤ R := (div_le_iff₀ hR0).mpr (by nlinarith)
  filter_upwards [escape hR,level_arcs hR] with p he ha Γ hΓ hh x hx
  have hp := (he Γ hΓ hh).1
  obtain ⟨γ,T,m,h⟩ := exists_upperStart hΓ hp
  obtain ⟨l,hl,r,hr,_,_,hlx,hrx,h₁,_⟩ :=
    ha Γ hΓ hh γ T m h _ (left_mem_Icc.mpr hv)
  obtain ⟨t,ht,htx⟩ := intermediate_value_Icc (hl.2.trans hr.1).le
    h.1.continuous.fst.continuousOn
    (show x ∈ Icc (γ l).1 (γ r).1 from
      ⟨hlx.le.trans (abs_le.mp hx).1,(abs_le.mp hx).2.trans hrx.le⟩)
  exact ⟨_,h.1.mem t,htx,hp _ (h.1.mem t),
    (h₁ _ ⟨hl.1.le.trans ht.1,ht.2.trans hr.2.le⟩).mpr ht⟩

/-- Unique hit as a point of the periodic image. There is no grazing
at the boundary q=1/2. -/
theorem bottom_unique :
    ∀ᶠ p : Params in 𝓝 0, ∀ Γ : Orbit, IsPeriodicOrbit p.field Γ →
      (∃ z ∈ Γ, 64 < q z) →
      (∃! z, z ∈ Γ ∧ Bottom z) ∧ (∀ z ∈ Γ, z.1 = 0 → q z ≠ 1/2) := by
  have hR : (1:ℝ) ≤ 2 := by norm_num
  filter_upwards [escape hR,level_arcs hR,eventually_small] with p he ha hs Γ hΓ hh
  have hh' : ∃ z ∈ Γ, 16*(2:ℝ)^2 < q z := by rwa [show 16*(2:ℝ)^2 = 64 by norm_num]
  obtain ⟨hp,_,hv⟩ := he Γ hΓ hh'
  have hne (z) (hz : z ∈ Γ) (hx : z.1 = 0) : q z ≠ 1/2 := by
    intro heq
    rcases hv z hz (by rw [heq]; constructor <;> norm_num) with h|h <;> linarith [h.2]
  refine ⟨?_,hne⟩
  obtain ⟨γ,T,m,h⟩ := exists_upperStart hΓ hp
  obtain ⟨l,hl,r,hr,_,_,hlx,hrx,h₁,_⟩ :=
    ha Γ hΓ hh' γ T m h (1/2) (by constructor <;> norm_num)
  have hq (t) (ht : t ∈ Icc l r) : q (γ t) ≤ 1/2 :=
    (h₁ _ ⟨hl.1.le.trans ht.1,ht.2.trans hr.2.le⟩).mpr ht
  obtain ⟨t,ht,htx⟩ := intermediate_value_Icc (hl.2.trans hr.1).le
    h.1.continuous.fst.continuousOn
    (show (0:ℝ) ∈ Icc (γ l).1 (γ r).1 by constructor <;> linarith)
  refine ⟨γ t,⟨h.1.mem t,htx,(hq t ht).lt_of_ne (hne _ (h.1.mem t) htx)⟩,?_⟩
  rintro z ⟨hz,hx,hqz⟩
  obtain ⟨u,hu,rfl⟩ := h.1.cover hz
  refine congrArg γ (unique_up_crossing (fun s => deriv_x (h.1.2.1 s)) ?_
    ((h₁ u ⟨hu.1,hu.2.le⟩).mp hqz.le) ht hx htx)
  exact fun s hs' hx' => bottom_velocity (abs_le.mp hs.2.1).2 hx'
    ⟨(hp _ (h.1.mem s)).le,hq s hs'⟩

end Params
end CrossZero
