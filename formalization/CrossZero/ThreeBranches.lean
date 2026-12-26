module

public import CrossZero.SimpleBranch
public import CrossZero.Saturation

@[expose] public section

/-! Joint continuation and exhaustion on an open neighbourhood.
The three height labels are fixed before varying the coefficients. -/
noncomputable section
open Set Filter Topology Metric
namespace CrossZero
namespace Params

variable {p : Params} {m : ℕ} {Q : Fin m → ℝ} {ε ρ : ℝ}

lemma simpleRoot.injective (hi : Function.Injective Q) (hs : ∀ i, p.simpleRoot (Q i)) :
    Function.Injective (fun i => p.rootOrbit (Q i)) := by
  intro i j he
  exact hi ((hs i).spec.2.2.symm.trans ((congrArg Qmax he).trans (hs j).spec.2.2))

theorem continue_family (hi : Function.Injective Q) (hs : ∀ i, p.simpleRoot (Q i))
    (he : ∀ i, cycleHausdorffDist (p.rootOrbit (Q i)) H < ε) :
    ∃ u : Fin m → Params → ℝ, (∀ i, u i p = Q i) ∧
      ∀ᶠ a in 𝓝 p, Function.Injective (fun i => u i a) ∧
        ∀ i, ContDiffAt ℝ 1 (u i) a ∧ a.simpleRoot (u i a) ∧
          cycleHausdorffDist (a.rootOrbit (u i a)) H < ε ∧
          Tendsto (fun x => cycleHausdorffDist (x.rootOrbit (u i x))
            (poincareEmbed '' a.rootOrbit (u i a))) (𝓝 a) (𝓝 0) := by
  choose u hu hc hr _ using fun i => (hs i).continue_height
  have ht (i) : Tendsto (u i) (𝓝 p) (𝓝 (Q i)) := by rw [← hu]; exact (hc i).continuousAt
  have hinj : ∀ᶠ a in 𝓝 p, Function.Injective (fun i => u i a) := by
    change ∀ᶠ a in 𝓝 p, ∀ ⦃i j⦄, u i a = u j a → i = j
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ _ => hij
    filter_upwards [((ht i).sub (ht j)).eventually_ne
      (sub_ne_zero.mpr (hi.ne hij))] with a ha
    exact fun h => (ha (sub_eq_zero.mpr h)).elim
  refine ⟨u,hu,hinj.and (eventually_all.mpr fun i => ?_)⟩
  have h := hs i
  filter_upwards [eventually_eventually_nhds.mpr (hr i),
    (tendsto_id.prodMk_nhds (ht i)).eventually (h.root.close_to h.1 h.2.1 (he i))]
    with a ha he'
  obtain ⟨hc',hs'⟩ := ha.self_of_nhds
  exact ⟨hc',hs',he' hs'.root,simpleRoot.continue_orbit hc'.continuousAt
    (ha.mono fun _ h' => h'.2)⟩

def ListsCycles (p : Params) (ρ ε : ℝ) (γ : Fin 3 → Orbit) : Prop :=
  Function.Injective γ ∧
  (∀ i, IsLimitCycle p.field (γ i) ∧ IsHyperbolic p.field (γ i) ∧
    InTube H ρ (γ i) ∧ cycleHausdorffDist (γ i) H < ε) ∧
  (∀ Γ, IsLimitCycle p.field Γ → InTube H ρ Γ → ∃ i, γ i = Γ) ∧
  N p.field H ρ = 3

lemma list_of_simple {T : Fin 3 → ℝ} (hi : Function.Injective T)
    (hs : ∀ i, p.simpleRoot (T i))
    (he : ∀ i, cycleHausdorffDist (p.rootOrbit (T i)) H < min ρ ε)
    (hg : geometricCount p.field (InTube H ρ) ≤ 3) :
    p.ListsCycles ρ ε (fun i => p.rootOrbit (T i)) := by
  have hu := simpleRoot.injective hi hs
  have ht (i) : InTube H ρ (p.rootOrbit (T i)) := by
    have hp := (hs i).spec.1.1
    exact inTube_of_hausdorffDist_lt nonempty_hemicycle isCompact_hemicycle
      (hp.nonempty.image _) ((periodicOrbit_isCompact hp).image continuous_poincareEmbed)
      ((he i).trans_le (min_le_left _ _))
  have h : Realizes p.field H 3 ρ := ⟨_,hu,fun i =>
    ⟨(hs i).spec.1,(hs i).spec.2.1,(he i).trans_le (min_le_left _ _)⟩⟩
  refine ⟨hu,fun i => ⟨(hs i).spec.1,(hs i).spec.2.1,ht i,
      (he i).trans_le (min_le_right _ _)⟩,?_,
      (h.exact_count nonempty_hemicycle isCompact_hemicycle (by norm_num; exact hg)).1⟩
  intro Γ hΓ h'
  exact exhaust_of_encard hu (s := {Γ | IsLimitCycle p.field Γ ∧ InTube H ρ Γ})
    (fun i => ⟨(hs i).spec.1, ht i⟩) (by rw [Fintype.card_fin]; norm_num; exact hg) Γ ⟨hΓ,h'⟩

theorem three_branches (hε : 0 < ε) :
    ∃ p : Params, p.B = 0 ∧ p.k < 0 ∧ ‖p‖ < ε ∧
      ∃ γ : Fin 3 → Params → Orbit, ∀ᶠ a in 𝓝 p,
        a.ListsCycles (captureRadius 64) ε (fun i => γ i a) ∧
        ∀ i, ContDiffAt ℝ 1 (fun x => Qmax (γ i x)) a ∧
          Tendsto (fun x => cycleHausdorffDist (γ i x) (poincareEmbed '' γ i a)) (𝓝 a) (𝓝 0) := by
  obtain ⟨M,hM,he⟩ := high_close (lt_min (captureRadius_pos (M := 64) (by norm_num)) hε)
  obtain ⟨p,⟨h₀,h₁,h₂,h₃⟩,hB,hk,Q,hi,hq⟩ := zero_shots (le_max_left 64 M)
    ((eventually_mem_set.mpr (ball_mem_nhds _ hε)).and
      (high_open.and (he.and (eventually_eventually_nhds.mpr tube_geometric))))
  have hs (i) : p.simpleRoot (Q i) := by
    have h := (le_max_left _ _).trans_lt (hq i).1
    exact ⟨by linarith,h₁ _ h (hq i).2.1,(hq i).2.1.2.2,(hq i).2.2⟩
  have hd (i) := h₂ _ (hs i).spec.1.1 ((hs i).spec.1.1.above_iff.mpr
    (by rw [(hs i).spec.2.2]; exact (le_max_right _ _).trans_lt (hq i).1))
  obtain ⟨u,_,hu⟩ := continue_family hi hs hd
  refine ⟨p,hB,hk,by simpa using h₀,fun i x => x.rootOrbit (u i x),?_⟩
  filter_upwards [eventually_eventually_nhds.mpr hu,h₃] with a ha hg
  obtain ⟨hi',he'⟩ := ha.self_of_nhds
  refine ⟨list_of_simple hi' (fun i => (he' i).2.1) (fun i => (he' i).2.2.1) hg,
    fun i => ⟨?_,(he' i).2.2.2⟩⟩
  exact (he' i).1.congr_of_eventuallyEq (ha.mono fun _ h => (h.2 i).2.1.spec.2.2)

end Params
end CrossZero
