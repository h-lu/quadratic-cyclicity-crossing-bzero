module

public import CrossZero.RadiusStatements

@[expose] public section

/-! Passing from the local inequality to the whole closure, including
the equality case on the boundary of the closed ball. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Radius

variable {D ρ a e R : ℝ} {fixed : Bool} {W : QuadField}

lemma inside (hD : 0 < D) (hd : D < a/2) {Y : QuadField}
    (hY : ‖Y-X_B (-D)‖ < a/2) : Y ∈ ball (X_B 0) a := by
  rw [mem_ball,dist_eq_norm]
  apply (norm_sub_le_norm_sub_add_norm_sub Y (X_B (-D)) (X_B 0)).trans_lt
  rw [norm_X_B_sub,sub_zero,abs_neg,abs_of_pos hD]
  linarith

lemma real_count {Y : QuadField} {m : ℕ} (h : Realizes Y H m ρ)
    (hn : N Y H ρ ≤ m) : N Y H ρ = m :=
  le_antisymm hn (h.le_count nonempty_hemicycle isCompact_hemicycle)

lemma approximable_closure (hw : eligible fixed D W) (hap : Approximable ρ W)
    (hn : ∀ᶠ X in 𝓝 W, N X H ρ ≤ 3) : W ∈ closure (three fixed ρ D) := by
  refine mem_closure_iff_frequently.mpr ?_
  intro hf
  obtain ⟨X,hX,⟨hx,hh⟩,hr⟩ := hap _ (hn.and hf)
  exact hh ⟨fun h => hX.trans (hw h),by simpa using real_count hr (by simpa)⟩

lemma nearest_of_comparison (hD : 0 < D) (hd : D < a/2)
    (hw : eligible fixed D W) (hR : ‖W-X_B (-D)‖ = R) (hr : R < a/2)
    (hap : Approximable ρ W) (hz : sep W = 0)
    (hn : ∀ Y ∈ ball (X_B 0) a, N Y H ρ ≤ 3 ∧ (3 ≤ N Y H ρ → 0 < sep Y) ∧
      (Y ∈ closure (three fixed ρ D) → 0 ≤ sep Y))
    (hc : ∀ Y ∈ ball (X_B 0) a, eligible fixed D Y → 0 ≤ sep Y → Y ≠ W →
      ‖W-X_B (-D)‖ < ‖Y-X_B (-D)‖) : Nearest fixed ρ D W R := by
  have hW := inside hD hd (hR.trans_lt hr)
  refine ⟨approximable_closure hw hap ?_,fun h => ?_,hR,fun Y hY hy => ?_⟩
  · filter_upwards [isOpen_ball.mem_nhds hW] with Y hy
    exact (hn Y hy).1
  · exact hz.not_gt ((hn W hW).2.1 h.2.ge)
  rcases lt_or_ge ‖Y-X_B (-D)‖ (a/2) with h|h
  · have ht := inside hD hd h
    exact hR.symm.trans_lt (hc Y ht (closure_eligible hY) ((hn Y ht).2.2 hY) hy)
  exact hr.trans_le h

lemma maximum_of_nearest (h : Nearest fixed ρ D W R) (hap : Approximable ρ W)
    (hn : ∀ Y, ‖Y-X_B (-D)‖ ≤ e → N Y H ρ ≤ 3)
    (hp : ∃ Y, Y.p20 = -D ∧ ‖Y-X_B (-D)‖ ≤ e ∧ Realizes Y H 2 ρ) :
    Threshold fixed ρ D e R := by
  unfold Threshold
  split
  · next hle =>
      have h₂ : ∀ Y, eligible fixed D Y → ‖Y-X_B (-D)‖ ≤ e → N Y H ρ ≤ 2 := by
        intro Y hy hY
        apply (ENat.lt_add_one_iff (by norm_num : (2:ℕ∞) ≠ ⊤)).mp
        change N Y H ρ < 3
        by_contra! hh
        have ht : Y ∈ three fixed ρ D := ⟨hy,le_antisymm (hn Y hY) hh⟩
        have hyw : Y ≠ W := fun heq => h.2.1 (heq ▸ ht)
        exact (h.2.2.2 Y (subset_closure ht) hyw).not_ge (hY.trans hle)
      obtain ⟨Y,hy,hY,hr⟩ := hp
      have hy' : eligible fixed D Y := fun _ => hy
      exact ⟨by simpa using h₂,Y,hy',hY,hr,real_count hr (by simpa using h₂ Y hy' hY)⟩
  · next hlt =>
      have hw : ‖W-X_B (-D)‖ < e := h.2.2.1.trans_lt (lt_of_not_ge hlt)
      have hc : Continuous (fun Y => ‖Y-X_B (-D)‖) := by fun_prop
      obtain ⟨Y,hy,hY,hr⟩ := hap _ ((hc.tendsto W).eventually (gt_mem_nhds hw))
      exact ⟨fun Y _ hY => by simpa using hn Y hY,Y,fun hi =>
        hy.trans (closure_eligible h.1 hi),hY.le,hr,real_count hr (by simpa using hn Y hY.le)⟩

end CrossZero.Radius
