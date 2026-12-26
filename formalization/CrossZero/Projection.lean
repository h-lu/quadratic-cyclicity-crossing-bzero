module

public import CrossZero.HighCount

@[expose] public section

/-! Logical equivalences for the two assertions of Theorem 2.
The scalar statements concern the actual arrival functions, and
all auxiliary parameters in a realization are shared by every root. -/

noncomputable section
open Filter Set Topology
namespace CrossZero

namespace Params

lemma norm_le_norm₂ (p : Params) : ‖p‖ ≤ p.norm₂ := by
  simp only [Prod.norm_def,Real.norm_eq_abs,max_le_iff]
  change |p.B| ≤ _ ∧ |p.k| ≤ _ ∧ |p.α| ≤ _ ∧ |p.b| ≤ _ ∧ |p.δ| ≤ _
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals
    unfold norm₂
    apply (Real.le_sqrt (abs_nonneg _) (by positivity)).mpr
    rw [sq_abs]
    nlinarith [sq_nonneg p.B,sq_nonneg p.k,sq_nonneg p.α,sq_nonneg p.b,sq_nonneg p.δ]

lemma eventually_iff {P : Params → Prop} :
    (∀ᶠ p : Params in 𝓝 0, P p) ↔ ∃ η > 0, ∀ p : Params, p.norm₂ < η → P p := by
  constructor
  · intro h
    obtain ⟨η,hη,he⟩ := Metric.eventually_nhds_iff.mp h
    exact ⟨η,hη,fun p hp => he (by rw [dist_zero_right]; exact p.norm_le_norm₂.trans_lt hp)⟩
  · rintro ⟨η,hη,he⟩
    exact (norm₂_continuous.continuousAt.eventually
      (gt_mem_nhds (show norm₂ 0 < η by rwa [norm₂_zero]))).mono fun p hp => he p hp

/-- Equation (9.1a), with the uniform cutoffs explicitly quantified. -/
def HighBound : Prop :=
  ∃ M ≥ (64:ℝ), ∀ᶠ p : Params in 𝓝 0, ∀ s : Finset ℝ,
    (∀ u ∈ s, M < u ∧ p.root u ∧ IsolatedZero p.f u) → ∑ u ∈ s, zeroOrder p.f u ≤ p.n

theorem projectionUpper_iff_tube :
    ProjectionUpper ↔ ∃ ρ > 0, ∀ᶠ p : Params in 𝓝 0, N p.field H ρ ≤ p.n := by
  constructor
  · rintro ⟨ρ,hρ,η,hη,h⟩
    exact ⟨ρ,hρ,eventually_iff.mpr ⟨η,hη,fun p => h p.B p.k p.α p.b p.δ⟩⟩
  · rintro ⟨ρ,hρ,h⟩
    obtain ⟨η,hη,he⟩ := eventually_iff.mp h
    exact ⟨ρ,hρ,η,hη,fun B k α b δ => he (B,k,α,b,δ)⟩

theorem projectionUpper_iff : ProjectionUpper ↔ HighBound := by
  rw [projectionUpper_iff_tube]
  constructor
  · rintro ⟨ρ,hρ,h⟩
    obtain ⟨M,hM,he⟩ := high_le_tube hρ
    refine ⟨M,hM,?_⟩
    filter_upwards [h,he] with p hp he'
    exact isolatedMass_le_iff.mp (he'.trans hp)
  · rintro ⟨M,hM,h⟩
    refine ⟨captureRadius M,captureRadius_pos (by linarith),?_⟩
    filter_upwards [h,tube_le_high hM] with p hp he
    exact he.trans (isolatedMass_le_iff.mpr hp)

def SimpleShots (p : Params) (m : ℕ) (M : ℝ) : Prop :=
  ∃ Q : Fin m → ℝ, Function.Injective Q ∧
    ∀ i, M < Q i ∧ p.root (Q i) ∧ p.D 1 (Q i) ≠ 0

theorem realizes_of_simple {ε : ℝ} (hε : 0 < ε) :
    ∃ M ≥ (64:ℝ), ∀ᶠ p : Params in 𝓝 0, ∀ m : ℕ, p.SimpleShots m M →
      Realizes p.field H m ε := by
  obtain ⟨R,_,hR⟩ := high_close hε
  refine ⟨max 64 R,le_max_left _ _,?_⟩
  filter_upwards [hR,high_multiplicity] with p hp hm m hs
  obtain ⟨Q,hi,hq⟩ := hs
  have hhi (i) : 64 < Q i := (le_max_left _ _).trans_lt (hq i).1
  have ho (i) := (hq i).2.1.orbit (by linarith [hhi i])
  refine ⟨fun i => p.rootOrbit (Q i),?_,?_⟩
  · exact fun i j he => hi ((ho i).2.symm.trans ((congrArg Qmax he).trans (ho j).2))
  · intro i
    obtain ⟨hΓ,he⟩ := ho i
    have hu := hm _ hΓ (by rw [he]; exact hhi i)
    have hh : IsHyperbolic p.field (p.rootOrbit (Q i)) :=
      (hu.2.2.2.2.2 1 one_ne_zero).mpr (by rw [he]; exact (hq i).2.2)
    exact ⟨hh.isLimitCycle hΓ,hh,hp _ hΓ (hΓ.above_iff.mpr (by rw [he]; exact (le_max_right _ _).trans_lt (hq i).1))⟩

theorem simple_of_realizes (M : ℝ) :
    ∃ ε > 0, ∀ᶠ p : Params in 𝓝 0, ∀ m : ℕ, Realizes p.field H m ε →
      p.SimpleShots m M := by
  have hM : 0 ≤ max 64 M := (show (0:ℝ) ≤ 64 by norm_num).trans (le_max_left _ _)
  refine ⟨captureRadius (max 64 M),captureRadius_pos hM,?_⟩
  filter_upwards [eventually_small,high_multiplicity] with p hs hm m hr
  obtain ⟨Γ,hi,he⟩ := hr
  refine ⟨fun i => Qmax (Γ i),fun i j e => hi ((he i).1.1.eq_of_max (he j).1.1 e),?_⟩
  intro i
  obtain ⟨⟨hΓ,_⟩,hh,hd⟩ := he i
  have ht := inTube_of_hausdorffDist_lt nonempty_hemicycle isCompact_hemicycle
    (hΓ.nonempty.image _) ((periodicOrbit_isCompact hΓ).image continuous_poincareEmbed) hd
  obtain ⟨_,Q,hQ,hz,_⟩ := capture hM hs hΓ ht
  have hq := (hΓ.above_iff (M := max 64 M)).mp ⟨_,hz,by rwa [q_upperTurn]⟩
  have hu := hm _ hΓ ((le_max_left _ _).trans_lt hq)
  exact ⟨(le_max_right _ _).trans_lt hq,hu.1,(hu.2.2.2.2.2 1 one_ne_zero).mp hh⟩

def HighSharp : Prop :=
  ∀ B k α : ℕ → ℝ, Tendsto B atTop (𝓝 0) → Tendsto k atTop (𝓝 0) →
    Tendsto α atTop (𝓝 0) →
    ∃ b δ : ℕ → ℝ, Tendsto b atTop (𝓝 0) ∧ Tendsto δ atTop (𝓝 0) ∧
      ∀ M : ℝ, ∀ᶠ j in atTop,
        SimpleShots (B j,k j,α j,b j,δ j) (bound (B j) (k j) (α j)) M

theorem projectionSharp_iff : ProjectionSharp ↔ HighSharp := by
  constructor
  · intro h B k α hB hk hα
    obtain ⟨b,δ,hb,hδ,he⟩ := h B k α hB hk hα
    have hp : Tendsto (fun j => (B j,k j,α j,b j,δ j)) atTop (𝓝 (0:Params)) :=
      hB.prodMk_nhds (hk.prodMk_nhds (hα.prodMk_nhds (hb.prodMk_nhds hδ)))
    refine ⟨b,δ,hb,hδ,fun M => ?_⟩
    obtain ⟨ε,hε,hu⟩ := simple_of_realizes M
    filter_upwards [hp.eventually hu,he ε hε] with i hi hΓ
    exact hi _ hΓ
  · intro h B k α hB hk hα
    obtain ⟨b,δ,hb,hδ,he⟩ := h B k α hB hk hα
    have hp : Tendsto (fun j => (B j,k j,α j,b j,δ j)) atTop (𝓝 (0:Params)) :=
      hB.prodMk_nhds (hk.prodMk_nhds (hα.prodMk_nhds (hb.prodMk_nhds hδ)))
    refine ⟨b,δ,hb,hδ,fun ε hε => ?_⟩
    obtain ⟨M,_,hu⟩ := realizes_of_simple hε
    filter_upwards [hp.eventually hu,he M] with i hi hΓ
    exact hi _ hΓ

theorem theorem2_iff : Theorem2 ↔ HighBound ∧ HighSharp :=
  and_congr projectionUpper_iff projectionSharp_iff

end Params
end CrossZero
