module

public import CrossZero.PathLabels

@[expose] public section

/-! Extend moving distances to the closed interval. The value at
distance zero is defined by saddle passage, without evaluating
a return map on a separatrix. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Transition
open Horizontal UpperArc
variable {a c h r v t y u g δ s β ε γ ξ θ Q : ℝ} {p : Settings}
open Saddle
variable {x : Full} {z : Arg}
namespace Setup
variable {P : Setup} {A η e : ℝ}
variable {i j m : ℝ}
variable {M : ℝ}

def distanceOf (P : Setup) (r δ : ℝ) (v : ℝ → ℝ) (g : ℝ) :=
  Classical.epsilon fun t => 0 < t ∧ P.height r δ g t = v g


namespace Route
variable (b : P.Route A η s e M ε r δ i j m)
include b

lemma gap_spec {v : ℝ → ℝ} (hg : |g| ≤ e)
    (hv : v g ∈ Ioo (P.height r δ g u) (P.height r δ g 0))
    (hr : (P.family r δ g).root (v g)) (hu : u ∈ Ioc (0:ℝ) s) :
    P.distanceOf r δ v g ∈ Ioo (0:ℝ) u ∧ P.height r δ g (P.distanceOf r δ v g) = v g ∧
      P.value r δ g (P.distanceOf r δ v g) = 0 := by
  obtain ⟨t,ht,he⟩ := P.height_between hu.1 hv
  obtain ⟨hp,hv'⟩ : 0 < P.distanceOf r δ v g ∧ P.height r δ g (P.distanceOf r δ v g) = v g :=
    Classical.epsilon_spec (show ∃ t, 0 < t ∧ P.height r δ g t = v g from ⟨_,ht.1,he⟩)
  have hm : P.distanceOf r δ v g < u := by
    by_contra! h
    rcases h.eq_or_lt with heq|hl
    · exact hv.1.ne (heq ▸ hv' : P.height r δ g u = v g)
    exact hv.1.not_ge (hv'.symm.trans_le (P.height_anti b.scale.1 hu.1.le hl g δ).le)
  refine ⟨⟨hp,hm⟩,hv',?_⟩
  rw [← (b.shot hg ⟨hp,hm.le.trans hu.2⟩).2,hv']
  exact hr.2.2

lemma gap_limit {v : ℝ → ℝ} {F : Filter ℝ}
    (hF : F ≤ 𝓝 a) (ha : |a| ≤ e) (hu : u ∈ Ioc (0:ℝ) s)
    (hv : ∀ᶠ g in F, |g| ≤ e ∧ v g ∈ Ioo (P.height r δ g u) (P.height r δ g 0) ∧
      (P.family r δ g).root (v g))
    (huniq : ∀ t ∈ Icc 0 u, P.value r δ a t = 0 → t = y) :
    Tendsto (P.distanceOf r δ v) F (𝓝 y) ∧ Tendsto v F (𝓝 (P.height r δ a y)) := by
  have he := hv.mono fun _ h => b.gap_spec h.1 h.2.1 h.2.2 hu
  have ht : Tendsto (P.distanceOf r δ v) F (𝓝 y) := by
    rw [tendsto_def]
    intro K hK
    apply by_ultra
    intro U hU
    obtain ⟨t,ht,hl⟩ := ultra_limit (U := U) (f := P.distanceOf r δ v) isCompact_Icc
      ((he.filter_mono hU).mono fun _ h => Ioo_subset_Icc_self h.1)
    have hi : Tendsto (fun g => g) (U : Filter ℝ) (𝓝 a) := hU.trans hF
    have hc := (b.joint (Icc_subset_Icc le_rfl hu.2 ht) ha b.chosen').tendsto.comp
      (hi.prodMk_nhds hl)
    have hz : P.value r δ a t = 0 := tendsto_nhds_unique hc
      (tendsto_const_nhds.congr' ((he.filter_mono hU).mono fun _ h => h.2.2.symm))
    rw [huniq t ht hz] at hl
    exact hl hK
  have hi : Tendsto (fun g => g) F (𝓝 a) := hF
  exact ⟨ht,((P.height_c (b.cuts _ ha).smooth y).continuousAt.tendsto.comp
    (hi.prodMk_nhds ht)).congr' (he.mono fun _ h => h.2.1)⟩

lemma contact_unique (ht : t ∈ Icc 0 s) (hz : P.value r δ j t = 0) : t = m := by
  have ht' : t ∈ Ioo (0:ℝ) s := by
    refine ⟨ht.1.lt_of_ne ?_,ht.2.lt_of_ne ?_⟩
    · rintro rfl
      exact (b.after_birth ⟨b.order,b.last.2.le⟩).ne hz
    rintro rfl
    exact (b.below b.right_bound).ne hz
  have h := b.fold.2.2 _ (b.between b.right_bound ht')
    ((b.shot b.right_bound (Ioo_subset_Ioc_self ht')).2.trans hz)
  exact le_antisymm (not_lt.mp (fun h' => (P.height_anti b.scale.1 b.middle.1.le h' j δ).ne h))
    (not_lt.mp (fun h' => (P.height_anti b.scale.1 ht.1 h' j δ).ne h.symm))

lemma tip_unique (ht : t ∈ Icc 0 m) (hz : P.value r δ i t = 0) : t = 0 := by
  by_contra hn
  have ht' : t ∈ Ioo (0:ℝ) s := ⟨ht.1.lt_of_ne (Ne.symm hn),ht.2.trans_lt b.middle.2⟩
  have h : i ∈ Ico (-e) j := ⟨b.birth.1.le,b.order⟩
  have he := (b.two (right_mem_Icc.mpr b.birth.1.le)).spec.2.2
  have hh := he _ (b.between b.left_bound ht') ((b.shot b.left_bound (Ioo_subset_Ioc_self ht')).2.trans hz)
  have hx := he _ (b.mid_inside h) (b.mid_spec h).2.root.2.2
  have hl := (hh.trans hx.symm).trans_lt (b.mid_spec h).1.2
  rcases ht.2.eq_or_lt with h'|h'
  · rw [h'] at hl;exact lt_irrefl _ hl
  exact hl.not_ge (P.height_anti b.scale.1 ht.1 h' i δ).le

end Route
end Setup
end CrossZero.Transition
