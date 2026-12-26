module

public import CrossZero.DiscBounds

@[expose] public section

/-! The converse direction of the tube-to-height reduction, §2.3.
All distances are great-circle distances; both Hausdorff inclusions
are required. -/

noncomputable section
open Filter Set Topology Metric
namespace CrossZero

def Above (Γ : Orbit) (M : ℝ) : Prop := ∃ z ∈ Γ, M < q z

lemma Above.mono {Γ : Orbit} {M M' : ℝ} (h : Above Γ M) (hle : M' ≤ M) : Above Γ M' := by
  obtain ⟨z,hz,hh⟩ := h
  exact ⟨z,hz,hle.trans_lt hh⟩

namespace Params

theorem high_hausdorff {R : ℝ} (hR : 2 ≤ R) :
    ∀ᶠ p : Params in 𝓝 0, ∀ Γ : Orbit, IsPeriodicOrbit p.field Γ →
      Above Γ (16*R^2) → cycleHausdorffDist Γ H ≤ Real.pi * (4/R) := by
  have hR₀ : 0 < R := by linarith
  have hR₁ : 1 ≤ R := by linarith
  have h₂ : Real.pi * (2/R) ≤ Real.pi * (4/R) :=
    mul_le_mul_of_nonneg_left (by gcongr; norm_num) Real.pi_pos.le
  have h₁ : Real.pi * (1/R) ≤ Real.pi * (4/R) :=
    mul_le_mul_of_nonneg_left (by gcongr; norm_num) Real.pi_pos.le
  filter_upwards [escape hR₁,bottom_span hR₁,upper_span hR,upper_norm hR] with
    p he hb hu hn Γ hΓ hh
  obtain ⟨hpos,_,hv⟩ := he Γ hΓ hh
  have heq (u) (hue : u ∈ equatorPos) :
      ∃ z ∈ Γ, dist u (poincareEmbed z) ≤ Real.pi * (2/R) := by
    obtain ⟨he',hs⟩ := direction_eq hue
    obtain ⟨L,hL,hl⟩ := hu Γ hΓ hh _ _ hs hue.2
    have hL' := (half_pos hR₀).trans_le hL
    refine ⟨_,hl,(dist_ray he' hL').trans (mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le)⟩
    rw [div_le_div_iff₀ hL' hR₀]
    linarith
  apply hausdorffDist_le_of_mem_dist (by positivity)
  · rintro _ ⟨z,hz,rfl⟩
    have hp := hpos _ hz
    rcases le_total (q z) (1/R) with hl|hl
    · refine ⟨_,Or.inl ⟨(z.1,-1),by change (1:ℝ) + -1 = 0; norm_num,rfl⟩,?_⟩
      rw [dist_comm]
      exact (dist_line z).trans ((mul_le_mul_of_nonneg_left (by rwa [abs_of_pos hp])
        Real.pi_pos.le).trans h₁)
    · suffices ∃ u ∈ equatorPos, dist u (poincareEmbed z) ≤ Real.pi * (2/R) by
        obtain ⟨u,hu',hle⟩ := this
        exact ⟨u,Or.inr hu',(dist_comm _ _).trans_le (hle.trans h₂)⟩
      rcases le_total (q z) 1 with hq|hq
      · have hx : R ≤ |z.1| := by
          rcases hv z hz ⟨hl,hq.trans hR₁⟩ with h|h
          · exact le_abs.mpr (.inr (by linarith [h.2]))
          · exact le_abs.mpr (.inl h.2.le)
        exact horizontal_approx hR₀ hx
          (by unfold q at hp hq; rw [abs_le]; constructor <;> linarith)
      · exact upper_approx hR₀ (by unfold q at hq; linarith) (hn Γ hΓ hh z hz hq)
  · rintro u (⟨⟨x,y⟩,hy,rfl⟩|hu')
    · change 1 + y = 0 at hy
      have ey : y = -1 := by linarith
      subst y
      rcases le_total |x| R with hx|hx
      · obtain ⟨z,hz,he',hq,hq'⟩ := hb Γ hΓ hh x hx
        refine ⟨_,mem_image_of_mem _ hz,?_⟩
        rw [← he']
        exact (dist_line z).trans ((mul_le_mul_of_nonneg_left (by rwa [abs_of_pos hq])
          Real.pi_pos.le).trans h₁)
      · obtain ⟨u,hu',hdu⟩ := horizontal_approx (y := -1) hR₀ hx (by norm_num)
        obtain ⟨z,hz,hd⟩ := heq u hu'
        refine ⟨_,mem_image_of_mem _ hz,(dist_triangle _ u _).trans ?_⟩
        rw [dist_comm _ u]
        exact (add_le_add hdu hd).trans_eq (by ring)
    · obtain ⟨z,hz,hd⟩ := heq _ hu'
      exact ⟨_,mem_image_of_mem _ hz,hd.trans h₂⟩

theorem high_close {ε : ℝ} (hε : 0 < ε) :
    ∃ M > (0:ℝ), ∀ᶠ p : Params in 𝓝 0, ∀ Γ : Orbit, IsPeriodicOrbit p.field Γ →
      Above Γ M → cycleHausdorffDist Γ H < ε := by
  obtain ⟨R,hR⟩ := exists_gt (max 2 (4*Real.pi/ε))
  have h₂ := (le_max_left _ _).trans_lt hR
  have hπ := (div_lt_iff₀ hε).mp ((le_max_right _ _).trans_lt hR)
  have hR₀ : 0 < R := by linarith
  refine ⟨16*R^2,by positivity,?_⟩
  filter_upwards [high_hausdorff h₂.le] with p hp Γ hΓ hh
  refine (hp Γ hΓ hh).trans_lt ?_
  rw [← mul_div_assoc,div_lt_iff₀ hR₀]
  linarith

theorem high_in_tube {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ M > (0:ℝ), ∀ᶠ p : Params in 𝓝 0, ∀ Γ : Orbit, IsPeriodicOrbit p.field Γ →
      Above Γ M → InTube H ρ Γ := by
  obtain ⟨M,hM,he⟩ := high_close hρ
  refine ⟨M,hM,?_⟩
  filter_upwards [he] with p hp Γ hΓ hh
  exact inTube_of_hausdorffDist_lt nonempty_hemicycle isCompact_hemicycle (hΓ.nonempty.image _)
    ((periodicOrbit_isCompact hΓ).image continuous_poincareEmbed) (hp Γ hΓ hh)

theorem tendsto_high {ι : Type*} {l : Filter ι} {p : ι → Params} {Γ : ι → Orbit}
    (hp : Tendsto p l (𝓝 0)) (hΓ : ∀ᶠ i in l, IsPeriodicOrbit (p i).field (Γ i))
    (hh : ∀ M, ∀ᶠ i in l, Above (Γ i) M) :
    Tendsto (fun i => cycleHausdorffDist (Γ i) H) l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨M,_,he⟩ := high_close hε
  filter_upwards [hp.eventually he,hΓ,hh M] with i h hi hi'
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (show 0 ≤ cycleHausdorffDist (Γ i) H from
    hausdorffDist_nonneg)]
  exact h _ hi hi'

end Params
end CrossZero
