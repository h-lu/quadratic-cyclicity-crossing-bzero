module

public import CrossZero.CuspCoordinate

@[expose] public section

attribute [local instance 2000] CrossZero.UniformUpper._proof_1

/-! Converse in terms of isolated periodic images. A cycle of weight
at least three gives the three intrinsic shooting equations, and the
unique solution determines the whole orbit in the original field. -/
noncomputable section
open Set Filter Topology Metric
namespace CrossZero
namespace Cusp
open Mixed
variable {p : Params} {Γ : Orbit} {ε M : ℝ} {x y : Space}

theorem high_converse :
    ∀ᶠ p : Params in 𝓝 0, ∀ Γ, IsPeriodicOrbit p.field Γ → 64 < Qmax Γ →
      3 ≤ limitCycleMultiplicity p.field Γ → Triple p (Qmax Γ) := by
  filter_upwards [Params.high_multiplicity,Params.high_order_test] with p hm ho Γ hΓ hq hn
  obtain ⟨hr,h,_⟩ := hm _ hΓ hq
  rw [ho _ hΓ hq 1 one_ne_zero] at hn
  have ht : ((2:ℕ):ℕ∞) ≤ zeroOrder (p.D 1) (Qmax Γ) := by
    apply (ENat.add_le_add_iff_right (by simp : (1:ℕ∞) ≠ ⊤)).mp
    convert hn using 1
    norm_num
  have hh := le_zeroOrder.mp ht
  exact ⟨h,hr.2.2,by simpa using hh 0 (by decide),by simpa using hh 1 (by decide)⟩

def Physical (ε M : ℝ) (x : Space) (w : Plane × Orbit) :=
  let p := chosen x w.1.1 w.1.2
  ‖p‖ < ε ∧ M < Qmax w.2 ∧ IsLimitCycle p.field w.2 ∧ 3 ≤ limitCycleMultiplicity p.field w.2

def imageAt (x y : Space) : Plane × Orbit :=
  ((y.1,y.2.1),(chosen x y.1 y.2.1).rootOrbit y.2.2)

lemma Cycle.actual (c : Cycle x y) (h : InRange ε M x y) : Physical ε M x (imageAt x y) :=
  ⟨h.1,h.2.1.trans_eq c.2.2.1.symm,c.1,c.2.1.ge⟩

lemma only_image (hM : 256 ≤ M) (c : Cycle x y) (u : ∀ y', InRange ε M x y' → y' = y)
    (hr : ∀ p : Params, ‖p‖ < ε → ∀ Γ, IsPeriodicOrbit p.field Γ → 64 < Qmax Γ →
      3 ≤ limitCycleMultiplicity p.field Γ → Triple p (Qmax Γ)) :
    ∀ w, Physical ε M x w → w = imageAt x y := by
  rintro ⟨⟨b,δ⟩,Γ⟩ ⟨he,hq,hΓ,hm⟩
  have hh : 64 < Qmax Γ := (show 64 < M by linarith).trans hq
  have ht := hr (chosen x b δ) he Γ hΓ.1 hh hm
  have hi := u (b,δ,Qmax Γ) ⟨he,hq,ht⟩
  subst y
  exact Prod.ext rfl (hΓ.1.eq_of_max c.1.1 c.2.2.1.symm)

end Cusp
open Cusp Mixed

theorem theorem21_orbits :
    ∃ ε > 0, ∃ M ≥ (256:ℝ), ∃ g : Space → Space, Approaches g ∧
    ∀ᶠ x in 𝓝 (0:Space), bound x.1 x.2.1 x.2.2 = 3 →
      InRange ε M x (g x) ∧ (∀ y, InRange ε M x y → y = g x) ∧
        AnalyticAt ℝ g x ∧ Cycle x (g x) ∧
        ∀ w, Physical ε M x w ↔ w = imageAt x (g x) := by
  obtain ⟨a,ha,hc⟩ := Metric.mem_nhds_iff.mp high_converse
  obtain ⟨⟨ε,M⟩,⟨c,h⟩,he⟩ := (((cutoff_near ranked_high closed_high).and anchor_count).and
    (tendsto_fst.eventually (eventually_mem_set.mpr (Ioo_mem_nhdsGT ha)))).exists
  refine ⟨ε,c.small,M,c.large,selection ε M,c.approaches h,?_⟩
  filter_upwards [c.both h,c.analytic h,c.data] with x hu hv hd hn
  have hi := (hu hn).chosen
  have hs := (hd hn _ hi).cycle c.large hi
  have hu' := fun y hy => (hu hn).unique (y₁ := y) hy hi
  refine ⟨hi,hu',hv hn,hs,fun w => ⟨only_image c.large hs hu' ?_ w,?_⟩⟩
  · intro p hp
    exact hc (a := p) (by rw [mem_ball,dist_zero_right];exact hp.trans he.2)
  rintro rfl
  exact hs.actual hi

end CrossZero
