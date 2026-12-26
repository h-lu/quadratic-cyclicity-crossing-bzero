module

public import CrossZero.PathChoice

@[expose] public section

/-! Strict direction after a first contact and the last nonnegative
value on a compact strip. No derivative of a maximum is used. -/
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

lemma beyond {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hc : ContinuousOn f (Icc a b))
    (h₀ : f a ≤ 0) (hd : ∀ g ∈ Icc a b, f g ≤ 0 → ∃ v < 0, HasDerivAt f v g) :
    f b < 0 := by
  obtain ⟨z,hz,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le) hc
  have h := (show f z ≤ f a from hm (left_mem_Icc.mpr hab.le)).trans h₀
  obtain ⟨v,hv,hv'⟩ := hd z hz h
  have he : z = b := by
    by_contra hn
    obtain ⟨y,hy,hy'⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT
      (lt_of_le_of_ne hz.2 hn))).and (Chords.signs_of_deriv_neg hv' hv).2).exists
    exact hy'.not_ge (hm ⟨hz.1.trans hy.1.le,hy.2.le⟩)
  obtain ⟨v,hv,hv'⟩ := hd a (left_mem_Icc.mpr hab.le) h₀
  obtain ⟨y,hy,hy'⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hab)).and
    (Chords.signs_of_deriv_neg hv' hv).2).exists
  subst z
  exact (show f b ≤ f y from hm (Ioo_subset_Icc_self hy)).trans_lt (hy'.trans_le h₀)

lemma last_nonneg {f : ℝ → ℝ → ℝ} (he : 0 < e)
    (hc : ∀ x ∈ Icc 0 e, ∀ t ∈ Icc (0:ℝ) s, ContinuousAt
      (fun z : ℝ × ℝ => f z.1 z.2) (x,t))
    (h₀ : ∃ t ∈ Icc 0 s, 0 < f 0 t) (hn : ∀ t ∈ Icc 0 s, f e t < 0) :
    ∃ x ∈ Ioo 0 e, ∃ t ∈ Icc 0 s, f x t = 0 ∧ (∀ u ∈ Icc 0 s, f x u ≤ 0) ∧
      ∀ y ∈ Ioc x e, ∀ u ∈ Icc 0 s, f y u < 0 := by
  let S := Icc (0:ℝ) e ×ˢ Icc (0:ℝ) s
  let F (z : ℝ × ℝ) := f z.1 z.2
  have hS : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hF : ContinuousOn F S := fun z hz => (hc _ hz.1 _ hz.2).continuousWithinAt
  have hT : IsCompact (S ∩ {z | 0 ≤ F z}) := by
    apply hS.of_isClosed_subset _ inter_subset_left
    apply hS.isClosed.inter_preimage_val_iff.mp
    exact isClosed_le continuous_const (continuousOn_iff_continuous_domRestrict.mp hF)
  have hr {x u : ℝ} (hx : x ∈ Ico 0 e) (hu : u ∈ Icc 0 s) (hp : 0 < f x u) :
      ∃ y ∈ Ioo x e, 0 < f y u := by
    have ht : ContinuousAt (fun y => f y u) x :=
      (hc _ (Ico_subset_Icc_self hx) _ hu).comp (f := fun y => (y,u)) (by fun_prop)
    exact ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hx.2)).and
      (ht.continuousWithinAt.eventually (lt_mem_nhds hp))).exists
  obtain ⟨u,hu,hp⟩ := h₀
  obtain ⟨y,hy,h₁⟩ := hr ⟨le_rfl,he⟩ hu hp
  have hy' : (y,u) ∈ S ∩ {z | 0 ≤ F z} := ⟨⟨Ioo_subset_Icc_self hy,hu⟩,h₁.le⟩
  obtain ⟨⟨x,t⟩,⟨⟨hx,ht⟩,hz⟩,hm⟩ :=
    hT.exists_isMaxOn ⟨_,hy'⟩ (f := Prod.fst) continuous_fst.continuousOn
  change 0 ≤ f x t at hz
  change x ∈ Icc 0 e at hx
  have hxe := hx.2.lt_of_ne (fun h => by subst x;exact (hn t ht).not_ge hz)
  have hxp : 0 < x := hy.1.trans_le (hm hy')
  have hy₁ (v : ℝ) (hv : v ∈ Ioc x e) (u : ℝ) (hu : u ∈ Icc 0 s) : f v u < 0 := by
    by_contra! h
    exact hv.1.not_ge (hm (show (v,u) ∈ S ∩ {z | 0 ≤ F z} from
      ⟨⟨⟨(hxp.trans hv.1).le,hv.2⟩,hu⟩,h⟩))
  have hu' (u : ℝ) (hu : u ∈ Icc 0 s) : f x u ≤ 0 := by
    by_contra! h
    obtain ⟨v,hv,hv'⟩ := hr ⟨hxp.le,hxe⟩ hu h
    exact (hy₁ v (Ioo_subset_Ioc_self hv) u hu).not_ge hv'.le
  exact ⟨x,⟨hxp,hxe⟩,t,ht,le_antisymm (hu' _ ht) hz,hu',hy₁⟩

end Setup
end CrossZero.Transition
