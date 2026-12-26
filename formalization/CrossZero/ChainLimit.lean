module

public import CrossZero.ChainHeight

@[expose] public section

/-! The two-sided Hausdorff limit of the finite graphic. -/
noncomputable section
open Filter Set Topology Metric
namespace CrossZero

variable {d R : ℝ}

theorem chain_hausdorff (hR : 2 ≤ R) (hd : 0 < d) (hs : d ≤ 1/(8*R^2)) :
    hausdorffDist (chain d) H ≤ Real.pi * (4/R) := by
  have hr : 0 < R := by linarith
  have h₂ : Real.pi * (2/R) ≤ Real.pi * (4/R) :=
    mul_le_mul_of_nonneg_left (by gcongr; norm_num) Real.pi_pos.le
  have he (u) (hu : u ∈ equatorPos) :
      ∃ w ∈ chain d, dist u w ≤ Real.pi * (2/R) := by
    obtain ⟨hw,hu'⟩ := direction_eq hu
    obtain ⟨t,ht,hm⟩ := chain_ray hR hd hs hu' hu.2
    have ht' := hr.trans_le ht
    refine ⟨_,hm,(dist_ray hw ht').trans (mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le)⟩
    rw [div_le_div_iff₀ ht' hr]
    linarith
  apply hausdorffDist_le_of_mem_dist (by positivity)
  · rintro _ (⟨x,_,rfl⟩|⟨x,hx,rfl⟩)
    · exact ⟨_,Or.inl ⟨(x,-1),by change (1:ℝ) + -1 = 0; norm_num,rfl⟩,by rw [dist_self]; positivity⟩
    have hy := (chain_dom hd).mp hx
    suffices ∃ u ∈ equatorPos, dist u (poincareEmbed (x,chainY d x)) ≤ Real.pi * (2/R) by
      obtain ⟨u,hu,hl⟩ := this
      exact ⟨_,Or.inr hu,(dist_comm _ _).trans_le (hl.trans h₂)⟩
    rcases le_total |x| R with h|h
    · have ht := chain_tall hR hd hs h
      exact upper_approx hr (by linarith) (by nlinarith [sq_nonneg x])
    rcases le_total (chainY d x) 0 with hl|hl
    · exact horizontal_approx hr h (by rw [abs_le]; constructor <;> linarith)
    · have hsq := pow_le_pow_left₀ hr.le h 2
      rw [sq_abs] at hsq
      exact upper_approx hr hl (by nlinarith [sq_nonneg (chainY d x)])
  · rintro u (⟨⟨x,y⟩,hy,rfl⟩|hu)
    · change 1+y = 0 at hy
      have heq : y = -1 := by linarith
      subst y
      rcases le_total |x| R with hx|hx
      · have hm := (chain_dom hd).mpr (show -1 ≤ chainY d x by linarith [chain_tall hR hd hs hx])
        exact ⟨_,Or.inl ⟨x,hm,rfl⟩,by rw [dist_self]; positivity⟩
      obtain ⟨u,hu,h₁⟩ := horizontal_approx (y := -1) hr hx (by norm_num)
      obtain ⟨w,hw,h₂'⟩ := he u hu
      refine ⟨w,hw,(dist_triangle _ u _).trans ?_⟩
      rw [dist_comm _ u]
      exact (add_le_add h₁ h₂').trans_eq (by ring)
    obtain ⟨w,hw,h⟩ := he _ hu
    exact ⟨w,hw,h.trans h₂⟩

theorem boundary_tendsto :
    Tendsto (fun B => hausdorffDist (boundary B) H) (𝓝 (0:ℝ)) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨R,hR⟩ := exists_gt (max 2 (4*Real.pi/ε))
  have h₂ := (le_max_left _ _).trans_lt hR
  have hπ := (div_lt_iff₀ hε).mp ((le_max_right _ _).trans_lt hR)
  have hr : 0 < R := by linarith
  have hb : -(1/(8*R^2)) < 0 := by exact neg_neg_of_pos (by positivity)
  filter_upwards [lt_mem_nhds hb] with B hB
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hausdorffDist_nonneg]
  unfold boundary
  split
  · next h =>
      refine (chain_hausdorff h₂.le (neg_pos.mpr h) (by linarith [show -(1/(8*R^2)) < B from hB])).trans_lt ?_
      rw [← mul_div_assoc,div_lt_iff₀ hr]
      linarith
  · rwa [hausdorffDist_self_zero]

theorem boundary_tube {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ B in 𝓝 (0:ℝ), ∀ Γ : Orbit, InTube (boundary B) (ρ/2) Γ → InTube H ρ Γ := by
  filter_upwards [boundary_tendsto.eventually (gt_mem_nhds (show 0 < ρ - ρ/2 by linarith))]
    with B hB Γ hΓ
  exact inTube_mono hB (boundary_nonempty B) (boundary_compact B) nonempty_hemicycle
    isCompact_hemicycle hΓ

end CrossZero
