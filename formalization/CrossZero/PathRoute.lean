module

public import CrossZero.PathCross

@[expose] public section

/-! A route on the original fields, with its common cut and its two
distinguished parameters. These data exist for any pair of shots. -/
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

structure Route (P : Setup) (A η s e M ε r δ i j m : ℝ) : Prop
    extends P.Landmarks 256 A η s e r δ i j m where
  cuts : ∀ g, |g| ≤ e → P.Cut s M ε r δ g

theorem routes (P : Setup) : ∃ A η s e M ε : ℝ, 0 < e ∧ e ≤ 1/16 ∧ 256 ≤ M ∧
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ δ i j m, P.Route A η s e M ε r δ i j m := by
  obtain ⟨A,η,hb⟩ := P.box 256
  obtain ⟨s,hs,h⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1))).and
    hb.slabs).exists
  obtain ⟨e,he,h'⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT
    (by norm_num : (0:ℝ) < 1/16))).and h).exists
  obtain ⟨M,ε,hM,hc⟩ := P.cuts hs.1 hs.2
  refine ⟨A,η,s,e,M,ε,he.1,he.2.le,hM,?_⟩
  filter_upwards [h',hc] with r b hr
  obtain ⟨δ,hd⟩ := b.choose
  obtain ⟨i,j,m,ht⟩ := hd.thresholds
  exact ⟨δ,i,j,m,ht,fun g hg => hr g δ (hg.trans he.2.le) hd.chosen'⟩

namespace Route
variable (b : P.Route A η s e M ε r δ i j m)
include b

lemma cutoff : 256 ≤ M := (b.cuts 0 b.g0).large

lemma shot (hg : |g| ≤ e) (ht : t ∈ Ioc (0:ℝ) s) :
    (P.family r δ g).openTurn (P.height r δ g t) ∧
    (P.family r δ g).f (P.height r δ g t) = P.value r δ g t := by
  have h := ((b.at_point (Ioc_subset_Icc_self ht) hg b.chosen').passage b.scale.1 ht.1).2
  exact ⟨h.domain,h.exactF⟩

lemma cut_neg (hg : |g| ≤ e) :
    (P.family r δ g).f (P.height r δ g s) < 0 :=
  (b.shot hg (right_mem_Ioc.mpr b.distance.1)).2.trans_lt (b.below hg)

lemma between (_hg : |g| ≤ e) (ht : t ∈ Ioo (0:ℝ) s) :
    P.height r δ g t ∈ Ioo (P.height r δ g s) (P.height r δ g 0) :=
  ⟨P.height_anti b.scale.1 ht.1.le ht.2 _ _,P.height_anti b.scale.1 le_rfl ht.1 _ _⟩

lemma live (hg : |g| ≤ e) (hy : y ∈ Ico M (P.height r δ g 0)) :
    (P.family r δ g).openTurn y := by
  have hh := b.cuts g hg
  rcases le_or_gt y (P.height r δ g s) with h|h
  · exact (hh.interior _ ⟨hy.1,h⟩).1
  obtain ⟨t,ht,rfl⟩ := P.height_between b.distance.1 ⟨h,hy.2⟩
  exact (b.shot hg (Ioo_subset_Ioc_self ht)).1

lemma closed_iff (hg : |g| ≤ e) :
    M < y ∧ (P.family r δ g).root y ↔
      y ∈ Ioo M (P.height r δ g 0) ∧ (P.family r δ g).f y = 0 := by
  constructor
  · exact fun h => ⟨⟨h.1,(b.cuts _ hg).ceiling _ h.2.1⟩,h.2.2.2⟩
  intro h
  have ho := b.live hg (Ioo_subset_Ico_self h.1)
  exact ⟨h.1.1,ho.1,ho.passes,h.2⟩

lemma simple (hg : |g| ≤ e) (hy : y ∈ Ioo M (P.height r δ g 0))
    (hz : (P.family r δ g).f y = 0) (hd : deriv (P.family r δ g).f y ≠ 0) :
    (P.family r δ g).simpleRoot y := by
  have ho := b.live hg (Ioo_subset_Ico_self hy)
  exact ⟨by linarith [b.cutoff,hy.1],ho,hz,mt (ho.critical_iff one_ne_zero).mpr hd⟩

lemma full (hg : |g| ≤ e) : Bound (P.family r δ g).f (Ioo M (P.height r δ g 0)) 3 :=
  fun u hu => (b.cuts _ hg).count.all u fun _ hx => (b.closed_iff hg).mpr (hu _ hx)

lemma segment (hg : |g| ≤ e) : Bound (P.family r δ g).f (Ioo M (P.height r δ g s)) 2 := by
  intro u hu
  have h := b.cuts _ hg
  apply h.count.band
  intro y hy
  obtain ⟨ht,he⟩ := hu _ hy
  obtain ⟨ho,hb⟩ := h.interior _ (Ioo_subset_Icc_self ht)
  exact ⟨ht.1,⟨ho.1,ho.passes,he⟩,hb⟩

end Route
end Setup
end CrossZero.Transition
