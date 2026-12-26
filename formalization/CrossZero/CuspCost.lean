module

public import CrossZero.CuspIntegrand

@[expose] public section

/-! Differentiation of the actual entry exponent on the full interval
of passage. Compactness is used at each fixed interior field. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Cusp
open Horizontal
variable {K : Set BasePoint} {n N : ℕ} {b : Chart K (n+1)} {W : Weight b (N+1)}
  {p : Settings} {x : BasePoint} {c a k θ l r u v y : ℝ}

open MeasureTheory

lemma on_strip {H : ℝ → ℝ → Prop} (h : ∀ t ∈ Icc l u, ∀ᶠ z : Plane in 𝓝 (0,t), H z.1 z.2) :
    ∃ s ∈ 𝓝 (0:ℝ), IsCompact s ∧ ∀ x ∈ s, ∀ t ∈ Icc l u, H x t := by
  have he : ∀ᶠ x in 𝓝 (0:ℝ), ∀ t ∈ Icc l u, H x t :=
    isCompact_Icc.eventually_forall_of_forall_eventually h
  obtain ⟨a,b,hab,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp he
  obtain ⟨c,hc,hc'⟩ := exists_between hab.1
  obtain ⟨d,hd,hd'⟩ := exists_between hab.2
  exact ⟨Icc c d,Icc_mem_nhds hc' hd,isCompact_Icc,fun _ hx =>
    hs ⟨hc.trans_le hx.1,hx.2.trans_lt hd'⟩⟩

lemma integrate {f g : ℝ → ℝ → ℝ} {s : Set ℝ} (hl : l ≤ u) (hs : s ∈ 𝓝 (0:ℝ))
    (hk : IsCompact s)
    (hf : ∀ x ∈ s, ContinuousOn (f x) (Icc l u))
    (hg : ContinuousOn (fun z : Plane => g z.1 z.2) (s ×ˢ Icc l u))
    (hd : ∀ x ∈ s, ∀ t ∈ Icc l u, HasDerivAt (fun y => f y t) (g x t) x) :
    HasDerivAt (fun x => ∫ t in l..u, f x t) (∫ t in l..u, g 0 t) 0 := by
  obtain ⟨B,hB⟩ := (hk.prod isCompact_Icc).exists_bound_of_continuousOn hg
  have h0 := mem_of_mem_nhds hs
  have h₁ : ContinuousOn (g 0) (Icc l u) :=
    hg.comp (f := fun t => (0,t)) (continuous_const.prodMk continuous_id).continuousOn
      (fun _ ht => ⟨h0,ht⟩)
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := f) (F' := g) hs ?_ ((hf 0 h0).intervalIntegrable_of_Icc hl) ?_ ?_
    (intervalIntegrable_const (c := B)) ?_).2
  · rw [uIoc_of_le hl]
    filter_upwards [hs] with x hx
    exact ((hf x hx).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · rw [uIoc_of_le hl]
    exact (h₁.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · rw [uIoc_of_le hl]
    exact ae_of_all _ fun t ht x hx => hB (x,t) ⟨hx,Ioc_subset_Icc_self ht⟩
  rw [uIoc_of_le hl]
  exact ae_of_all _ fun t ht x hx => hd x hx t (Ioc_subset_Icc_self ht)

lemma cost_law (hc : 0 < c) (hm : 0 < p.m) (hl : l ∈ Ioo (0:ℝ) 1)
    (ha : allowed b c p l 1) (θ : ℝ) :
    HasDerivAt (fun t => b.cost c (shift p θ t) l 1)
      (∫ u in l..(1:ℝ), changeRate b c θ p u) 0 ∧
    ContinuousOn (changeRate b c θ p) (Icc l 1) := by
  have h (u : ℝ) (hu : u ∈ Icc l 1) : 0 < b.full c (shift p θ 0) u := by
    rw [shift_zero]
    exact full_pos hc hm.le (hl.1.trans_le hu.1) (ha u hu)
  obtain ⟨s,hs,hk,he⟩ := on_strip (H := fun t u => 0 < b.full c (shift p θ t) u)
    (fun u hu => (full_cont b c θ hm (hl.1.trans_le hu.1)).eventually (lt_mem_nhds (h u hu)))
  have hg : ContinuousOn (fun z : Plane => changeRate b c θ (shift p θ z.1) z.2)
      (s ×ˢ Icc l 1) := fun z hz =>
    (change_cont hc hm (hl.1.trans_le hz.2.1) (he _ hz.1 _ hz.2)).continuousWithinAt
  have hf (x : ℝ) (hx : x ∈ s) : ContinuousOn (b.rate c (shift p θ x)) (Icc l 1) := by
    intro u hu
    have hh := rate_cont hc hm (hl.1.trans_le hu.1) (he x hx u hu)
    exact (hh.comp (x := u) (f := fun t => (x,t))
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have hd := integrate (f := fun t => b.rate c (shift p θ t))
    (g := fun t => changeRate b c θ (shift p θ t)) hl.2.le hs hk hf hg
    (fun x hx u hu => rate_deriv hc hm (hl.1.trans_le hu.1) (he x hx u hu))
  rw [shift_zero] at hd
  refine ⟨hd,?_⟩
  rw [← shift_zero p θ]
  exact hg.comp (f := fun t => (0,t)) (continuous_const.prodMk continuous_id).continuousOn
    (fun _ ht => ⟨mem_of_mem_nhds hs,ht⟩)

end CrossZero.Cusp
