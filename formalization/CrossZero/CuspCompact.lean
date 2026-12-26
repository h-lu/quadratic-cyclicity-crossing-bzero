module

public import CrossZero.CuspBox

@[expose] public section

/-! Compactness over an interior point of the slice sector, in the
original variables, given exclusion at the compactified boundary. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Cusp
open Mixed UpperArc Realization Metric
variable {x y : Space} {ε M r : ℝ}

def Interior (ε M : ℝ) (x : Space) := (∀ b δ, Row (chosen x b δ)) ∧
  ∀ (p : Params) (Q : ℝ), base p = x → 0 < Q → Tight p Q → ‖p‖ < ε ∧ M < Q

lemma Cutoffs.pos (c : Cutoffs ε M) : 0 < M := by linarith [c.large]

lemma Cutoffs.interior (c : Cutoffs ε M) :
    ∀ᶠ x in 𝓝 (0:Space), Positive x → Interior ε M x :=
  (close_base.and (close_all c.small c.pos)).mono fun _ hi hx => ⟨hi.1 hx,hi.2⟩

lemma Interior.row (i : Interior ε M x) {p : Params} (he : base p = x) : Row p := by
  subst x
  exact i.1 p.b p.δ

lemma record_mem (h : InRange ε M x y) (hm : 0 < M) (i : Interior ε M x) :
    (chosen x y.1 y.2.1,y.2.2⁻¹) ∈ records := by
  exact ⟨i.1 _ _,inv_pos.mpr (hm.trans h.2.1),by rw [inv_inv]; exact h.2.2⟩

lemma Cutoffs.compact (c : Cutoffs ε M) (i : Interior ε M x)
    {ι : Type*} {U : Ultrafilter ι} {X Y : ι → Space} (hx : Tendsto X (U : Filter ι) (𝓝 x))
    (hi : ∀ᶠ j in (U : Filter ι), Interior ε M (X j) ∧ InRange ε M (X j) (Y j)) :
    ∃ y, InRange ε M x y ∧ Tendsto Y (U : Filter ι) (𝓝 y) := by
  let P j := chosen (X j) (Y j).1 (Y j).2.1
  let z j := (Y j).2.2⁻¹
  have he : ∀ᶠ j in (U : Filter ι), (P j,z j) ∈ closedBall (0:Params) ε ×ˢ Icc 0 M⁻¹ := by
    filter_upwards [hi] with j hj
    rw [Set.mem_prod,mem_closedBall,dist_zero_right]
    exact ⟨hj.2.1.le,(inv_pos.mpr (c.pos.trans hj.2.2.1)).le,
      (inv_anti₀ c.pos hj.2.2.1.le)⟩
  obtain ⟨⟨p,u⟩,⟨hp,hu⟩,ht⟩ := ultra_limit ((isCompact_closedBall _ _).prod isCompact_Icc) he
  have hv : base p = x := tendsto_nhds_unique
    ((base_continuous.tendsto p).comp ht.fst_nhds) hx
  have ha : (p,u) ∈ closure records := mem_closure_of_tendsto ht
    (hi.mono fun _ hj => record_mem hj.2 c.pos hj.1)
  rw [mem_closedBall,dist_zero_right] at hp
  have hr := i.row hv
  obtain ⟨h₀,hq⟩ := c.closed p u hp hu hr ha
  have htight := (c.regular p u⁻¹ hp ((le_inv_comm₀ c.pos h₀).mpr hu.2) hr hq).1
  obtain ⟨h₁,h₂⟩ := i.2 p u⁻¹ hv (inv_pos.mpr h₀) htight
  refine ⟨vars p u⁻¹,?_,?_⟩
  · subst x
    exact ⟨h₁,h₂,hq⟩
  have hP : Tendsto P (U : Filter ι) (𝓝 p) := ht.fst_nhds
  have hQ : Tendsto z (U : Filter ι) (𝓝 u) := ht.snd_nhds
  have hQ' : Tendsto (fun j => (Y j).2.2) (U : Filter ι) (𝓝 u⁻¹) := by
    simpa [z] using hQ.inv₀ h₀.ne'
  have hb := hP.snd_nhds.snd_nhds.snd_nhds
  exact hb.fst_nhds.prodMk_nhds (hb.snd_nhds.prodMk_nhds hQ')

theorem Cutoffs.cover (c : Cutoffs ε M) (i : Interior ε M x) {A : Space × Space → Prop}
    (h : ∀ y, InRange ε M x y → ∀ᶠ z in 𝓝 (x,y), A z) :
    ∀ᶠ u in 𝓝 x, ∀ v, Interior ε M u ∧ InRange ε M u v → A (u,v) := by
  apply Peak.by_ultra_forall
  intro U hU Y hy
  have hx : Tendsto id (U : Filter Space) (𝓝 x) := tendsto_id.mono_left hU
  obtain ⟨y,he,ht⟩ := c.compact i hx hy
  exact (hx.prodMk_nhds ht).eventually (h y he)

end CrossZero.Cusp
