module

public import CrossZero.OrbitSelection

@[expose] public section

/-! Theorems 1 and 2 with explicit, exhaustive orbit families in a
fixed tube. Every listed simple orbit carries the same-field return
order statement on every transverse line. -/
noncomputable section
open Filter Set Topology Metric
namespace CrossZero
variable {X : QuadField} {Γ : Orbit} {G : Graphic} {m : ℕ} {ρ ε : ℝ} {γ : Fin m → Orbit}

lemma fixedCount_pos (B : ℝ) : 0 < fixedCount B := by unfold fixedCount;split <;> decide
lemma bound_pos (B k α : ℝ) : 0 < bound B k α := by unfold bound;split_ifs <;> decide

theorem theorem1_orbits :
    UniformUpper ∧ ∃ r > 0, ∀ B : ℝ, |B| < r →
      cyclicity B = fixedCount B ∧
      ∃ ρ > 0, ∃ η > 0,
        (∀ Y : QuadField, ‖Y-X_B B‖ < η → N Y (boundary B) ρ ≤ fixedCount B) ∧
        ∃ (X : ℕ → QuadField) (γ : ℕ → Fin (fixedCount B) → Orbit),
          Tendsto X atTop (𝓝 (X_B B)) ∧
          (∀ j, (X j).p20 = B ∧ ‖X j-X_B B‖ < η ∧
            CompleteList (X j) (boundary B) ρ (fixedCount B) (γ j)) ∧
          Tendsto (fun j => maxDistance (boundary B) (γ j) (fixedCount_pos B)) atTop (𝓝 0) := by
  obtain ⟨r,hr,h⟩ := fixed_bases
  refine ⟨uniform_upper,r,hr,fun B hb => ?_⟩
  obtain ⟨he,hs⟩ := h _ hb
  obtain ⟨ρ,hρ,η,hη,hu⟩ := cyclicity_le_iff.mp he.le
  let d (j : ℕ) := 1/((j:ℝ)+1)
  have hd : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hi (j : ℕ) : ∃ Y : QuadField, ∃ γ, Y.p20 = B ∧ ‖Y-X_B B‖ < η ∧
      ‖Y-X_B B‖ < d j ∧ CompleteList Y (boundary B) ρ (fixedCount B) γ ∧
      ∀ i, cycleHausdorffDist (γ i) (boundary B) < d j := by
    obtain ⟨Y,hb',hy,hy'⟩ := hs _ (lt_min (lt_min hρ hη) (show 0 < d j by unfold d;positivity))
    obtain ⟨hη',hv'⟩ := lt_min_iff.mp hy
    have hv := (lt_min_iff.mp hη').2
    obtain ⟨γ,hg,hg'⟩ := hy'.list (boundary_nonempty B) (boundary_compact B)
      ((min_le_left _ _).trans (min_le_left _ _)) (hu _ hv)
    exact ⟨Y,γ,hb',hv,hv',hg,fun i => (hg' i).trans_le (min_le_right _ _)⟩
  choose Y γ hY using hi
  refine ⟨he,ρ,hρ,η,hη,hu,Y,γ,Metric.tendsto_nhds.mpr ?_,
    fun j => ⟨(hY j).1,(hY j).2.1,(hY j).2.2.2.1⟩,?_⟩
  · intro ε hε
    filter_upwards [hd.eventually (gt_mem_nhds hε)] with j hj
    rw [dist_eq_norm]
    exact (hY j).2.2.1.trans hj
  have hh (j : ℕ) := maxDistance_bound (fixedCount_pos B) (hY j).2.2.2.2
  exact squeeze_zero (fun j => (hh j).1) (fun j => (hh j).2.le) hd

theorem theorem2_orbits :
    ∃ ρ > 0, ∃ η > 0,
      (∀ p : Params, p.norm₂ < η → N p.field H ρ ≤ p.n) ∧
      ∀ B k α : ℕ → ℝ, Tendsto B atTop (𝓝 0) → Tendsto k atTop (𝓝 0) →
        Tendsto α atTop (𝓝 0) →
        ∃ b δ : ℕ → ℝ, Tendsto b atTop (𝓝 0) ∧ Tendsto δ atTop (𝓝 0) ∧
          Tendsto (fun j => Y (B j) (k j) (α j) (b j) (δ j)) atTop (𝓝 (X_B 0)) ∧
          ListedSequence (fun j => Y (B j) (k j) (α j) (b j) (δ j)) H ρ
            (fun j => bound (B j) (k j) (α j)) (fun _ => bound_pos ..) := by
  obtain ⟨⟨ρ,hr,η,he,hu⟩,ha⟩ := theorem2
  refine ⟨ρ,hr,η,he,fun p => hu p.B p.k p.α p.b p.δ,?_⟩
  intro B k α hB hk hα
  obtain ⟨b,δ,hb,hδ,hh⟩ := ha B k α hB hk hα
  let p : ℕ → Params := fun j => (B j,k j,α j,b j,δ j)
  have hp : Tendsto p atTop (𝓝 0) :=
    hB.prodMk_nhds (hk.prodMk_nhds (hα.prodMk_nhds (hb.prodMk_nhds hδ)))
  refine ⟨b,δ,hb,hδ,?_,select_images nonempty_hemicycle isCompact_hemicycle hr _ ?_ hh⟩
  · simpa only [Params.field_zero] using! (Params.field_continuous.tendsto 0).comp hp
  have hn := (Params.norm₂_continuous.tendsto 0).comp hp
  rw [Params.norm₂_zero] at hn
  filter_upwards [hn.eventually (gt_mem_nhds he)] with j hj
  exact hu _ _ _ _ _ hj

end CrossZero
