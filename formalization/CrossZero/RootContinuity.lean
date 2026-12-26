module

public import CrossZero.FlightContinuity

@[expose] public section

/-! Compact convergence of the whole image of a closed shot. -/
noncomputable section
open Set Filter Topology Metric
namespace CrossZero
namespace Params
variable {p : Params} {σ Q ε : ℝ}

lemma arc_image {γ : ℝ → Plane} (hs : Segment (σ • p.field) γ (p.shot σ Q).1)
    (hz : γ 0 = upperTurn p.δ Q) (ht : 0 < (p.shot σ Q).1) :
    γ '' Icc 0 (p.shot σ Q).1 = p.arc σ Q '' Icc (0:ℝ) 1 := by
  have he (b : ℝ) (hb : b ∈ Icc (0:ℝ) 1) : p.arc σ Q b = γ (b*(p.shot σ Q).1) :=
    trajectory_eq (x := init σ (p,Q)) hs hz _ (along_unit ht.le hb)
  ext z
  constructor
  · rintro ⟨t,hm,rfl⟩
    have hb : t/(p.shot σ Q).1 ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg hm.1 ht.le,(div_le_one ht).mpr hm.2⟩
    exact ⟨_,hb,by rw [he _ hb,div_mul_cancel₀ _ ht.ne']⟩
  rintro ⟨b,hb,rfl⟩
  exact ⟨_,along_unit ht.le hb,(he b hb).symm⟩

theorem root.cover (h : p.root Q) (hq : 1/2 ≤ Q) (z : Plane) :
    z ∈ p.rootOrbit Q ↔ ∃ σ ∈ ({1,-1} : Set ℝ), ∃ b ∈ Icc (0:ℝ) 1, p.arc σ Q b = z := by
  obtain ⟨⟨ht,hw,γ,hγ,hz,he,_⟩,ht',_,γ',hγ',hz',he',_⟩ := h.2.1.hits
  rw [show p.FR Q = p.FL Q from (sub_eq_zero.mp h.2.2).symm] at he'
  have hn : γ (p.shot 1 Q).1 ≠ γ 0 := by
    rw [he,hz]
    intro e
    have hh := hw.2
    rw [e,q_upperTurn] at hh
    exact hh.not_ge hq
  obtain ⟨Γ,hΓ,hu,_,hc⟩ := hγ.close hγ' ht ht' (hz.trans hz'.symm) (he.trans he'.symm) hn
  have ho := h.orbit hq
  rw [hz] at hu
  have heq := ho.1.eq_of_max hΓ (ho.2.trans (hΓ.max_of_regular h.1 hu).symm)
  rw [heq,hc,arc_image (p := p) (σ := 1) (by simpa using hγ) hz ht,
    arc_image hγ' hz' ht']
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff,or_and_right,exists_or,
    exists_eq_left,mem_image]

theorem root.close_images (h : p.root Q) (hq : 1/2 < Q) (ho : p.openTurn Q) (hε : 0 < ε) :
    ∀ᶠ v : Params × ℝ in 𝓝 (p,Q), v.1.root v.2 →
      cycleHausdorffDist (v.1.rootOrbit v.2) (poincareEmbed '' p.rootOrbit Q) < ε := by
  filter_upwards [ho.2.1.compare (half_pos hε),ho.2.2.compare (half_pos hε),
    (continuous_snd.tendsto (p,Q)).eventually (lt_mem_nhds hq)] with v hl hr hv h'
  have he (σ : ℝ) (hσ : σ ∈ ({1,-1} : Set ℝ)) (b) (hb : b ∈ Icc (0:ℝ) 1) :
      dist (poincareEmbed (v.1.arc σ v.2 b)) (poincareEmbed (p.arc σ Q b)) < ε/2 := by
    simp only [mem_insert_iff, mem_singleton_iff] at hσ
    rcases hσ with rfl|rfl
    · exact hl _ hb
    exact hr _ hb
  refine lt_of_le_of_lt (hausdorffDist_le_of_mem_dist (half_pos hε).le ?_ ?_) (half_lt_self hε)
  · rintro _ ⟨z,hz,rfl⟩
    obtain ⟨σ,hσ,b,hb,rfl⟩ := (h'.cover (le_of_lt hv) z).mp hz
    exact ⟨_,mem_image_of_mem _ ((h.cover hq.le _).mpr ⟨σ,hσ,b,hb,rfl⟩),(he σ hσ b hb).le⟩
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨σ,hσ,b,hb,rfl⟩ := (h.cover hq.le z).mp hz
  exact ⟨_,mem_image_of_mem _ ((h'.cover (le_of_lt hv) _).mpr ⟨σ,hσ,b,hb,rfl⟩),
    (dist_comm _ _).trans_le (he σ hσ b hb).le⟩

theorem root.close_to {G : Graphic} (h : p.root Q) (hq : 1/2 < Q) (ho : p.openTurn Q)
    (hε : cycleHausdorffDist (p.rootOrbit Q) G < ε) :
    ∀ᶠ v : Params × ℝ in 𝓝 (p,Q), v.1.root v.2 →
      cycleHausdorffDist (v.1.rootOrbit v.2) G < ε := by
  filter_upwards [h.close_images hq ho (sub_pos.mpr hε),
    (continuous_snd.tendsto (p,Q)).eventually (lt_mem_nhds hq)] with v hv ht h'
  have h₁ := (h'.orbit (le_of_lt ht)).1
  have h₂ := (h.orbit hq.le).1
  have hf := hausdorffEDist_ne_top_of_nonempty_of_bounded
    (h₁.nonempty.image poincareEmbed) (h₂.nonempty.image poincareEmbed)
    ((periodicOrbit_isCompact h₁).image continuous_poincareEmbed).isBounded
    ((periodicOrbit_isCompact h₂).image continuous_poincareEmbed).isBounded
  exact (hausdorffDist_triangle hf).trans_lt (lt_sub_iff_add_lt.mp (hv h'))

end Params
end CrossZero
