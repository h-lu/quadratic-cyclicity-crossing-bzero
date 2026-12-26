module

public import CrossZero.OrbitWitness

@[expose] public section

/-! The maximum is over one finite family, chosen independently of
the tolerance. The cardinality may change along the sequence. -/
noncomputable section
open Filter Set Topology Metric
namespace CrossZero
variable {X : QuadField} {Γ : Orbit} {G : Graphic} {m : ℕ} {ρ ε : ℝ} {γ : Fin m → Orbit}

def maxDistance (G : Graphic) (γ : Fin m → Orbit) (hm : 0 < m) :=
  Finset.univ.sup' (show (Finset.univ : Finset (Fin m)).Nonempty from
    ⟨⟨0,hm⟩,Finset.mem_univ _⟩) (fun i => cycleHausdorffDist (γ i) G)

lemma maxDistance_bound (hm : 0 < m) (h : ∀ i, cycleHausdorffDist (γ i) G < ε) :
    0 ≤ maxDistance G γ hm ∧ maxDistance G γ hm < ε := by
  refine ⟨?_,(Finset.sup'_lt_iff _).mpr fun i _ => h i⟩
  exact (hausdorffDist_nonneg (s := poincareEmbed '' γ ⟨0,hm⟩) (t := G)).trans
    (Finset.le_sup' (f := fun i => cycleHausdorffDist (γ i) G) (Finset.mem_univ _))

lemma Realizes.list (h : Realizes X G m ε) (hn : G.Nonempty) (hc : IsCompact G)
    (he : ε ≤ ρ) (hu : N X G ρ ≤ m) :
    ∃ γ, CompleteList X G ρ m γ ∧ ∀ i, cycleHausdorffDist (γ i) G < ε := by
  obtain ⟨γ,hi,hg⟩ := h
  refine ⟨γ,full_list hu hi ?_,fun i => (hg i).2.2⟩
  intro i
  have hp := (hg i).1.1
  exact ⟨(hg i).1,(hg i).2.1,inTube_of_hausdorffDist_lt hn hc (hp.nonempty.image _)
    ((periodicOrbit_isCompact hp).image continuous_poincareEmbed) ((hg i).2.2.trans_le he)⟩

lemma CompleteList.near (h : CompleteList X G ρ m γ) (hn : G.Nonempty)
    (hc : IsCompact G) (he : ε ≤ ρ) (ha : Realizes X G m ε) :
    ∀ i, cycleHausdorffDist (γ i) G < ε := by
  obtain ⟨γ',hh,hd⟩ := ha.list hn hc he h.count.le
  intro i
  obtain ⟨j,hj⟩ := (hh.all _).mp ((h.all _).mpr ⟨i,rfl⟩)
  rw [← hj]
  exact hd j

def ListedSequence (X : ℕ → QuadField) (G : Graphic) (ρ : ℝ) (m : ℕ → ℕ)
    (hm : ∀ j, 0 < m j) : Prop :=
  ∃ γ : ∀ j, Fin (m j) → Orbit,
    (∀ᶠ j in atTop, CompleteList (X j) G ρ (m j) (γ j)) ∧
    Tendsto (fun j => maxDistance G (γ j) (hm j)) atTop (𝓝 0)

theorem select_images {X : ℕ → QuadField} {m : ℕ → ℕ}
    (hn : G.Nonempty) (hc : IsCompact G) (hr : 0 < ρ) (hm : ∀ j, 0 < m j)
    (hu : ∀ᶠ j in atTop, N (X j) G ρ ≤ m j)
    (ha : ∀ ε > 0, ∀ᶠ j in atTop, Realizes (X j) G (m j) ε) :
    ListedSequence X G ρ m hm := by
  classical
  let γ := fun j => Classical.epsilon (CompleteList (X j) G ρ (m j))
  have hh : ∀ᶠ j in atTop, CompleteList (X j) G ρ (m j) (γ j) := by
    filter_upwards [hu,ha _ hr] with j hj he
    obtain ⟨f,hf,_⟩ := he.list hn hc le_rfl hj
    exact Classical.epsilon_spec (show ∃ g, CompleteList (X j) G ρ (m j) g from ⟨_,hf⟩)
  refine ⟨γ,hh,Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  filter_upwards [hh,ha _ (lt_min hr hε)] with j hj he
  obtain ⟨hl,hb⟩ := maxDistance_bound (hm j) (hj.near hn hc (min_le_left _ _) he)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hl]
  exact hb.trans_le (min_le_right _ _)

end CrossZero
