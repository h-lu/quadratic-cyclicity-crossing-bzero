module

public import CrossZero.ThreeBranches

@[expose] public section

/-! A two-sided window of continuation at B=0 for the same three
hyperbolic cycles of a fixed perturbation. The endpoints of the
window are regular, with no assertion about the maximal interval. -/
noncomputable section
open Set Filter Topology Metric
namespace CrossZero

abbrev Perturbation := ℝ × ℝ × ℝ × ℝ

def slice (a : Perturbation) (B : ℝ) : Params := (B,a)

@[fun_prop] lemma slice_smooth (a : Perturbation) :
    ContDiff ℝ (⊤ : ℕ∞) (slice a) := contDiff_id.prodMk contDiff_const

theorem slice_constant (a : Perturbation) (B : ℝ) :
    (slice a B).field - X_B B = (slice a 0).field - X_B 0 :=
  Y_sub_base B a.1 a.2.1 a.2.2.1 a.2.2.2

theorem crossing_window {ε : ℝ} (hε : 0 < ε) :
    ∃ a : Perturbation, a.1 < 0 ∧ ‖a‖ < ε ∧
      ∃ r ∈ Ioo (0:ℝ) ε, ∃ γ : Fin 3 → ℝ → Orbit, ∀ B, |B| ≤ r →
        (slice a B).ListsCycles (captureRadius 64) ε (fun i => γ i B) ∧
        ∀ i, ContDiffAt ℝ 1 (fun x => Qmax (γ i x)) B ∧
          Tendsto (fun x => cycleHausdorffDist (γ i x) (poincareEmbed '' γ i B))
            (𝓝 B) (𝓝 0) := by
  obtain ⟨p,hB,hk,hp,γ,hγ⟩ := Params.three_branches hε
  have ht : Tendsto (slice p.2) (𝓝 0) (𝓝 p) := by
    have he : slice p.2 0 = p := Prod.ext hB.symm rfl
    simpa only [he] using (slice_smooth p.2).continuous.tendsto 0
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp (ht.eventually hγ)
  have hpos := lt_min hε hδ
  have hlt := half_lt_self hpos
  refine ⟨p.2,hk,(show ‖p.2‖ ≤ ‖p‖ by rw [Prod.norm_def]; exact le_max_right _ _).trans_lt hp,
    min ε δ/2,⟨half_pos hpos,hlt.trans_le (min_le_left _ _)⟩,
    fun i B => γ i (slice p.2 B),fun B h => ?_⟩
  have h₀ : dist B 0 < δ := by simpa using h.trans_lt (hlt.trans_le (min_le_right _ _))
  obtain ⟨hs,he⟩ := hd h₀
  have hc : ContDiffAt ℝ 1 (slice p.2) B := (slice_smooth p.2).contDiffAt.of_le (by simp)
  exact ⟨hs,fun i => ⟨(he i).1.comp B hc,(he i).2.comp hc.continuousAt⟩⟩

/-- The same labels cross zero in the original coordinates. There is no
shrinking of the tube with j. Closeness of entire trajectories is uniform
both in the label and in B throughout each closed interval. -/
theorem crossing_sequence :
    ∃ ρ > 0, ∃ a : ℕ → Perturbation, ∃ r : ℕ → ℝ, ∃ γ : ℕ → Fin 3 → ℝ → Orbit,
      Tendsto a atTop (𝓝 0) ∧ Tendsto r atTop (𝓝 0) ∧
      (∀ j, (a j).1 < 0 ∧ 0 < r j ∧ ∀ B, |B| ≤ r j →
        (slice (a j) B).field - X_B B = (slice (a j) 0).field - X_B 0 ∧
        (slice (a j) B).ListsCycles ρ (1/((j:ℝ)+1)) (fun i => γ j i B) ∧
        ∀ i, ContDiffAt ℝ 1 (fun x => Qmax (γ j i x)) B ∧
          Tendsto (fun x => cycleHausdorffDist (γ j i x) (poincareEmbed '' γ j i B))
            (𝓝 B) (𝓝 0)) ∧
      ∀ ε > 0, ∀ᶠ j in atTop, ∀ B, |B| ≤ r j → ∀ i, cycleHausdorffDist (γ j i B) H < ε := by
  have ht : Tendsto (fun j : ℕ => 1/((j:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  choose a hk ha r hr γ hγ using fun j : ℕ => crossing_window
    (ε := 1/((j:ℝ)+1)) (by positivity)
  refine ⟨_,captureRadius_pos (M := 64) (by norm_num),a,r,γ,?_,?_,?_,?_⟩
  · refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [ht.eventually (gt_mem_nhds hε)] with j hj
    rw [dist_zero_right]
    exact (ha j).trans hj
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun j => (hr j).1.le) (fun j => (hr j).2.le)
  · exact fun j => ⟨hk j,(hr j).1,fun B h => ⟨slice_constant _ _,hγ j B h⟩⟩
  intro ε hε
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with j hj B h i
  exact ((hγ j B h).1.2.1 i).2.2.2.trans hj

end CrossZero
