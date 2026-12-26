module

public import CrossZero.PathInner

@[expose] public section

/-! Two simple outer roots before the last contact, precisely one
double root there, and none to its right. The separating section
chosen once at the last contact distinguishes the two branches. -/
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
namespace Route
variable (b : P.Route A η s e M ε r δ i j m)
include b

lemma central (hg : g ∈ Ioo i j) : |g| ≤ e :=
  abs_le.mpr ⟨(b.birth.1.trans hg.1).le,(hg.2.trans b.last.2).le⟩

lemma mid_pos (hg : g ∈ Ico (-e) j) :
    0 < (P.family r δ g).f (P.height r δ g m) := by
  have hv : |g| ≤ e := abs_le.mpr ⟨hg.1,(hg.2.trans b.last.2).le⟩
  rw [(b.shot hv (Ioo_subset_Ioc_self b.middle)).2]
  exact b.centre hg

lemma mid_single (hg : g ∈ Ico (-e) j) :
    Single (P.family r δ g) (P.height r δ g s) (P.height r δ g m) := by
  have hv : |g| ≤ e := abs_le.mpr ⟨hg.1,(hg.2.trans b.last.2).le⟩
  have hx := b.between hv b.middle
  have hh := (b.outer hv).mono (Ioo_subset_Ioo le_rfl hx.2.le)
  obtain ⟨y,hy,hz,hd,h₁⟩ := hh.up hx.1
    (b.interval_c hv (b.cuts _ hv).mark.le hx.2) (b.cut_neg hv) (b.mid_pos hg)
  exact ⟨y,hy,b.outside_simple hv ⟨hy.1,hy.2.trans hx.2⟩ hz hd.ne',h₁⟩

lemma last_single (hg : g ∈ Ioo i j) :
    Single (P.family r δ g) (P.height r δ g m) (P.height r δ g 0) := by
  have hv := b.central hg
  have h₀ := b.after_birth (g := g) ⟨hg.1,(hg.2.trans b.last.2).le⟩
  have h₁ := b.cont b.o hv b.chosen'
  obtain ⟨t,ht,hn⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT b.middle.1)).and
    (h₁.continuousWithinAt.eventually (gt_mem_nhds h₀))).exists
  have ht' : t ∈ Ioo (0:ℝ) s := ⟨ht.1,ht.2.trans b.middle.2⟩
  have he := (b.shot hv (Ioo_subset_Ioc_self ht')).2.trans_lt hn
  have hx := b.between hv b.middle
  have hy := b.between hv ht'
  have hmt := P.height_anti b.scale.1 ht.1.le ht.2 g δ
  have hq : g ∈ Ico (-e) j := ⟨(b.birth.1.trans hg.1).le,hg.2⟩
  obtain ⟨y,hy',hz⟩ := intermediate_value_Ioo' hmt.le
    (b.interval_c hv ((b.cuts _ hv).mark.trans hx.1).le hy.2)
      (show (0:ℝ) ∈ _ from ⟨he,b.mid_pos hq⟩)
  obtain ⟨v,hh,hv',_⟩ := b.mid_single hq
  have hm := (b.outer hv).remove₂ (x := v) ⟨hh.1,hh.2.trans hx.2⟩ hv'.root.2.2
  have hu : Bound (P.family r δ g).f (Ioo (P.height r δ g m) (P.height r δ g 0)) 1 :=
    hm.mono fun x hx' => ⟨⟨hx.1.trans hx'.1,hx'.2⟩,(hh.2.trans hx'.1).ne'⟩
  have hh' := Ioo_subset_Ioo le_rfl hy.2.le hy'
  exact ⟨y,hh',b.outside_simple hv ⟨hx.1.trans hh'.1,hh'.2⟩ hz
    (hu.simple hh' hz),fun _ hx hz' => hu.unique hh' hz hx hz'⟩

lemma fold_value : (P.family r δ j).f (P.height r δ j m) = 0 :=
  (b.shot b.right_bound (Ioo_subset_Ioc_self b.middle)).2.trans b.contact

lemma maximum : IsMaxOn (P.family r δ j).f
    (Ioo (P.height r δ j s) (P.height r δ j 0)) (P.height r δ j m) := by
  intro y hy
  obtain ⟨t,ht,rfl⟩ := P.height_between b.distance.1 hy
  change (P.family r δ j).f (P.height r δ j t) ≤ (P.family r δ j).f (P.height r δ j m)
  rw [(b.shot b.right_bound (Ioo_subset_Ioc_self ht)).2,b.fold_value]
  exact b.peak _ (Ioo_subset_Icc_self ht)

lemma stationary : deriv (P.family r δ j).f (P.height r δ j m) = 0 := by
  have hh := b.between b.right_bound b.middle
  have hm : IsLocalMax (P.family r δ j).f (P.height r δ j m) :=
    b.maximum.isLocalMax (Ioo_mem_nhds hh.1 hh.2)
  have hd := (b.shot b.right_bound (Ioo_subset_Ioc_self b.middle)).1.f_smooth
  exact hm.hasDerivAt_eq_zero (hd.differentiableAt (by simp)).hasDerivAt

theorem fold : zeroOrder (P.family r δ j).f (P.height r δ j m) = 2 ∧
    deriv (deriv (P.family r δ j).f) (P.height r δ j m) ≠ 0 ∧
    ∀ y ∈ Ioo (P.height r δ j s) (P.height r δ j 0), (P.family r δ j).f y = 0 →
      y = P.height r δ j m :=
  (b.outer b.right_bound).double (b.between b.right_bound b.middle) b.fold_value b.stationary

lemma after_fold (hg : g ∈ Ioc j e) (hy : y ∈ Ioo (P.height r δ g s) (P.height r δ g 0)) :
    (P.family r δ g).f y < 0 := by
  have hv : |g| ≤ e := abs_le.mpr ⟨(b.birth.1.trans (b.order.trans hg.1)).le,hg.2⟩
  obtain ⟨t,ht,rfl⟩ := P.height_between b.distance.1 hy
  rw [(b.shot hv (Ioo_subset_Ioc_self ht)).2]
  exact b.beyond_last hg (Ioo_subset_Icc_self ht)

end Route
end Setup
end CrossZero.Transition
