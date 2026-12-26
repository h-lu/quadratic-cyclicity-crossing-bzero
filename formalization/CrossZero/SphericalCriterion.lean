module

public import CrossZero.PositiveSigns

@[expose] public section

/-! A geometric criterion for convergence to the original hemicycle. -/

noncomputable section
open Filter Set Topology Metric
namespace CrossZero

theorem spherical_bound {R : ℝ} {Γ : Orbit} (hR : 2 ≤ R)
    (hpos : ∀ z ∈ Γ, 0 < q z)
    (hv : ∀ z ∈ Γ, q z ∈ Icc (1/R) R → R < |z.1|)
    (hb : ∀ x : ℝ, |x| ≤ R → ∃ z ∈ Γ, z.1 = x ∧ 0 < q z ∧ q z ≤ 1/R)
    (hu : ∀ X Y : ℝ, X^2 + Y^2 = 1 → 0 ≤ Y → ∃ L : ℝ, R/2 ≤ L ∧ (L*X,L*Y) ∈ Γ) :
    cycleHausdorffDist Γ H ≤ Real.pi * (4/R) := by
  have hR₀ : 0 < R := by linarith
  have hR₁ : 1 ≤ R := by linarith
  have h₂ : Real.pi * (2/R) ≤ Real.pi * (4/R) :=
    mul_le_mul_of_nonneg_left (by gcongr; norm_num) Real.pi_pos.le
  have h₁ : Real.pi * (1/R) ≤ Real.pi * (4/R) :=
    mul_le_mul_of_nonneg_left (by gcongr; norm_num) Real.pi_pos.le
  have hn (z) (hz : z ∈ Γ) (hq : 1 ≤ q z) : (R/2)^2 ≤ z.1^2 + z.2^2 := by
    rcases le_total (q z) R with ha|ha
    · have hR' : 1/R ≤ 1 := (div_le_iff₀ hR₀).mpr (by linarith)
      have hh := hv z hz ⟨hR'.trans hq,ha⟩
      nlinarith [sq_abs z.1,sq_nonneg z.2]
    unfold q at ha
    nlinarith [sq_nonneg z.1]
  have heq (u) (hue : u ∈ equatorPos) :
      ∃ z ∈ Γ, dist u (poincareEmbed z) ≤ Real.pi * (2/R) := by
    obtain ⟨he',hs⟩ := direction_eq hue
    obtain ⟨L,hL,hl⟩ := hu _ _ hs hue.2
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
          exact (hv z hz ⟨hl,hq.trans hR₁⟩).le
        exact horizontal_approx hR₀ hx
          (by unfold q at hp hq; rw [abs_le]; constructor <;> linarith)
      · exact upper_approx hR₀ (by unfold q at hq; linarith) (hn z hz hq)
  · rintro u (⟨⟨x,y⟩,hy,rfl⟩|hu')
    · change 1 + y = 0 at hy
      have ey : y = -1 := by linarith
      subst y
      rcases le_total |x| R with hx|hx
      · obtain ⟨z,hz,he',hq,hq'⟩ := hb x hx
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

end CrossZero
