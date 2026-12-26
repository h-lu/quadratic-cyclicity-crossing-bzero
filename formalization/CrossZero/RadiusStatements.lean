module

public import CrossZero.RadiusComparison

@[expose] public section

attribute [local instance 2000] CrossZero.UniformUpper._proof_1

/-! The two coefficient spaces and the literal closed-ball maximum.
In the restricted case the affine slice is closed, so the ambient
closure used below equals the relative closure in that slice. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Radius

def eligible (fixed : Bool) (D : ℝ) (Y : QuadField) := fixed = true → Y.p20 = -D

def three (fixed : Bool) (ρ D : ℝ) : Set QuadField :=
  {Y | eligible fixed D Y ∧ N Y H ρ = 3}

def Nearest (fixed : Bool) (ρ D : ℝ) (W : QuadField) (R : ℝ) : Prop :=
  W ∈ closure (three fixed ρ D) ∧ W ∉ three fixed ρ D ∧ ‖W-X_B (-D)‖ = R ∧
    ∀ Y ∈ closure (three fixed ρ D), Y ≠ W → R < ‖Y-X_B (-D)‖

def Maximum (fixed : Bool) (ρ D e : ℝ) (m : ℕ) : Prop :=
  (∀ Y, eligible fixed D Y → ‖Y-X_B (-D)‖ ≤ e → N Y H ρ ≤ m) ∧
  ∃ Y, eligible fixed D Y ∧ ‖Y-X_B (-D)‖ ≤ e ∧ Realizes Y H m ρ ∧ N Y H ρ = m

def Threshold (fixed : Bool) (ρ D e R : ℝ) : Prop :=
  Maximum fixed ρ D e (if e ≤ R then 2 else 3)

lemma closure_eligible {fixed : Bool} {ρ D : ℝ} {Y : QuadField}
    (h : Y ∈ closure (three fixed ρ D)) : eligible fixed D Y := by
  intro hf
  have h' : three fixed ρ D ⊆ {X | X.p20 = -D} := fun X hx => hx.1 hf
  exact (closure_minimal h' (isClosed_eq QuadField.continuous_p20 continuous_const)) h

lemma tube : ∃ r > 0, ∃ a > 0, ∀ ρ ≤ r, ∀ Y ∈ ball (X_B 0) a,
    N Y H ρ ≤ 3 ∧ (3 ≤ N Y H ρ → 0 < sep Y) ∧
    (∀ fixed D, Y ∈ closure (three fixed ρ D) → 0 ≤ sep Y) := by
  obtain ⟨r,hr,h⟩ := necessary
  obtain ⟨a,ha,he⟩ := Metric.eventually_nhds_iff.mp
    ((eventually_eventually_nhds.mpr h).and (sep_smooth.eventually (by simp)))
  refine ⟨r,hr,a,ha,fun ρ hρ Y hY => ?_⟩
  obtain ⟨hN,hp⟩ := (he hY).1.self_of_nhds ρ hρ
  refine ⟨hN,hp,fun fixed D hc => ?_⟩
  apply le_of_tendsto_of_tendsto_of_frequently tendsto_const_nhds (he hY).2.continuousAt.tendsto
  exact ((mem_closure_iff_frequently.mp hc).and_eventually (he hY).1).mono
    fun X hx => ((hx.2 ρ hρ).2 hx.1.2.ge).le

lemma two_near {ρ : ℝ} (hr : 0 < ρ) : ∀ᶠ D in 𝓝[>] (0:ℝ),
    ∀ e > 0, ∃ Y, Y.p20 = -D ∧ ‖Y-X_B (-D)‖ ≤ e ∧ Realizes Y H 2 ρ := by
  have ht : Tendsto Neg.neg (𝓝[>] (0:ℝ)) (𝓝[<] 0) := by
    simpa using (tendsto_neg_nhdsGT (a := (0:ℝ)))
  filter_upwards [ht.eventually fixed_negative,
    (boundary_tendsto.comp (ht.mono_right nhdsWithin_le_nhds)).eventually
      (gt_mem_nhds (half_pos hr))] with D hd hb e he
  obtain ⟨Y,hy,hY,γ,hi,hγ⟩ := hd.2 _ (lt_min he (half_pos hr))
  refine ⟨Y,hy,hY.le.trans (min_le_left _ _),γ,hi,fun i => ?_⟩
  obtain ⟨hl,hh,hc⟩ := hγ i
  refine ⟨hl,hh,?_⟩
  have hf := hausdorffEDist_ne_top_of_nonempty_of_bounded
    (hl.1.nonempty.image poincareEmbed) (boundary_nonempty (-D))
    ((periodicOrbit_isCompact hl.1).image continuous_poincareEmbed).isBounded
    (boundary_compact (-D)).isBounded
  exact (hausdorffDist_triangle hf).trans_lt
    ((add_lt_add (hc.trans_le (min_le_right _ _)) hb).trans_eq (add_halves _))

end CrossZero.Radius
