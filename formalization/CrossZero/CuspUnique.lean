module

public import CrossZero.CuspCompact

@[expose] public section

/-! The property of having exactly one solution is locally constant.
This uses only the graph through each solution and the compactness of
the entire fibre, including solutions outside the chosen graph. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Cusp
open Mixed UpperArc Realization Metric
variable {x y : Space} {ε M r : ℝ}

lemma InRange.localize (h : InRange ε M x y) (hl : LocalBranch x y) :
    ∃ ψ : Space → Space, AnalyticAt ℝ ψ x ∧ ψ x = y ∧
      (∀ᶠ u in 𝓝 x, InRange ε M u (ψ u)) ∧
      ∀ᶠ z : Space × Space in 𝓝 (x,y), InRange ε M z.1 z.2 → ψ z.1 = z.2 := by
  obtain ⟨ψ,ha,he,hr,hu⟩ := hl
  have hc : Tendsto (fun t => (t,ψ t)) (𝓝 x) (𝓝 (x,y)) := by
    rw [← he]
    exact tendsto_id.prodMk_nhds ha.continuousAt
  have hp := ((unpack_continuous.tendsto (x,y)).comp hc).fst_nhds
  exact ⟨ψ,ha,he,(hp.norm.eventually (gt_mem_nhds h.1)).and
    ((hc.snd_nhds.snd_nhds.snd_nhds.eventually (lt_mem_nhds h.2.1)).and hr),
    hu.mono fun _ hi hh => hi hh.2.2⟩

lemma Cutoffs.branch (c : Cutoffs ε M) (i : Interior ε M x) (h : InRange ε M x y) :
    LocalBranch x y :=
  (c.regular _ _ h.1.le h.2.1.le (i.1 y.1 y.2.1) h.2.2).2.2.1

lemma Cutoffs.one (c : Cutoffs ε M) (i : Interior ε M x) (h : Unique ε M x) :
    ∀ᶠ u in 𝓝 x, Interior ε M u → Unique ε M u := by
  obtain ⟨y,hy,hu⟩ := h
  obtain ⟨ψ,_,_,hp,he⟩ := hy.localize (c.branch i hy)
  have hc := c.cover i (A := fun z => InRange ε M z.1 z.2 → ψ z.1 = z.2)
    (fun v hv => (hu _ hv).symm ▸ he)
  filter_upwards [hc,hp] with u hi hu' hi'
  exact ⟨ψ u,hu',fun v hv => (hi v ⟨hi',hv⟩ hv).symm⟩

lemma Cutoffs.other (c : Cutoffs ε M) (i : Interior ε M x) (h : ¬ Unique ε M x) :
    ∀ᶠ u in 𝓝 x, Interior ε M u → ¬ Unique ε M u := by
  by_cases hs : ∃ y, InRange ε M x y
  · obtain ⟨y,hy⟩ := hs
    have h' : ¬ ∀ v, InRange ε M x v → v = y := fun hv => h ⟨y,hy,hv⟩
    push Not at h'
    obtain ⟨v,hv,hne⟩ := h'
    obtain ⟨ψ,hψ,he,hp,_⟩ := hy.localize (c.branch i hy)
    obtain ⟨φ,hφ,hg,hq,_⟩ := hv.localize (c.branch i hv)
    have hd : φ x ≠ ψ x := by rwa [he,hg]
    filter_upwards [hp,hq,(hφ.continuousAt.sub hψ.continuousAt).eventually_ne (sub_ne_zero.mpr hd)]
      with u hu ht hn _ h₁
    exact hn (sub_eq_zero.mpr (ExistsUnique.unique h₁ ht hu))
  have hc := c.cover i (A := fun _ => False) (fun v hv => (hs ⟨v,hv⟩).elim)
  filter_upwards [hc] with u hu hi he
  obtain ⟨v,hv,_⟩ := he
  exact hu v ⟨hi,hv⟩

lemma Cutoffs.locally (c : Cutoffs ε M) (i : Interior ε M x) :
    ∀ᶠ u in 𝓝 x, Interior ε M u → (Unique ε M x ↔ Unique ε M u) := by
  by_cases h : Unique ε M x
  · exact (c.one i h).mono fun _ hu hi => iff_of_true h (hu hi)
  exact (c.other i h).mono fun _ hu hi => iff_of_false h (hu hi)

end CrossZero.Cusp
