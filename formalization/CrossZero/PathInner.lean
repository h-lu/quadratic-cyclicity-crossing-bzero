module

public import CrossZero.PathRoute

@[expose] public section

/-! Uniqueness and simplicity of the inner closing turn throughout
the route. At most two units of multiplicity remain outside the cut. -/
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

def Single (p : Params) (l u : ℝ) :=
  ∃ y ∈ Ioo l u, p.simpleRoot y ∧ ∀ x ∈ Ioo l u, p.f x = 0 → x = y

namespace Route
variable (b : P.Route A η s e M ε r δ i j m)
include b

lemma cut_lt (_hg : |g| ≤ e) : P.height r δ g s < P.height r δ g 0 :=
  P.height_anti b.scale.1 le_rfl b.distance.1 _ _

lemma interval_c (hg : |g| ≤ e) {l u : ℝ} (hl : M ≤ l) (hu : u < P.height r δ g 0) :
    ContinuousOn (P.family r δ g).f (Icc l u) :=
  fun _ hx => (b.live hg ⟨hl.trans hx.1,hx.2.trans_lt hu⟩).f_smooth.continuousAt.continuousWithinAt

theorem inner (hg : |g| ≤ e) :
    Single (P.family r δ g) M (P.height r δ g s) := by
  have h := b.cuts _ hg
  obtain ⟨y,hy,hz,hd,hu⟩ := (b.segment hg).down h.mark (b.interval_c hg le_rfl (b.cut_lt hg))
    h.start (b.cut_neg hg)
  exact ⟨y,hy,b.simple hg ⟨hy.1,hy.2.trans (b.cut_lt hg)⟩ hz hd.ne,hu⟩

lemma outer (hg : |g| ≤ e) :
    Bound (P.family r δ g).f (Ioo (P.height r δ g s) (P.height r δ g 0)) 2 := by
  obtain ⟨y,hy,he,_⟩ := b.inner hg
  have h := (b.full hg).remove₃ (x := y) ⟨hy.1,hy.2.trans (b.cut_lt hg)⟩ he.root.2.2
  exact h.mono fun x hx => ⟨⟨(b.cuts _ hg).mark.trans hx.1,hx.2⟩,(hy.2.trans hx.1).ne'⟩

lemma outside_simple (hg : |g| ≤ e)
    (hy : y ∈ Ioo (P.height r δ g s) (P.height r δ g 0))
    (hz : (P.family r δ g).f y = 0) (hd : deriv (P.family r δ g).f y ≠ 0) :
    (P.family r δ g).simpleRoot y :=
  b.simple hg ⟨(b.cuts _ hg).mark.trans hy.1,hy.2⟩ hz hd

lemma positive_tip (hg : |g| ≤ e) (h : 0 ≤ P.value r δ g 0) :
    ∃ u ∈ Ioo (0:ℝ) s, ∀ y ∈ Ico (P.height r δ g u) (P.height r δ g 0),
      0 < (P.family r δ g).f y := by
  obtain ⟨u,hu,hm⟩ := b.rises b.chosen' hg
  refine ⟨u,hu,?_⟩
  intro y hy
  have ht : ∃ t ∈ Ioc (0:ℝ) u, P.height r δ g t = y := by
    rcases hy.1.eq_or_lt with h|h
    · exact ⟨u,right_mem_Ioc.mpr hu.1,h⟩
    obtain ⟨t,ht,he⟩ := P.height_between hu.1 ⟨h,hy.2⟩
    exact ⟨t,Ioo_subset_Ioc_self ht,he⟩
  obtain ⟨t,ht,rfl⟩ := ht
  rw [(b.shot hg ⟨ht.1,ht.2.trans hu.2.le⟩).2]
  exact h.trans_lt (hm (left_mem_Icc.mpr hu.1.le) (Ioc_subset_Icc_self ht) ht.1)

lemma two (hg : g ∈ Icc (-e) i) :
    Single (P.family r δ g) (P.height r δ g s) (P.height r δ g 0) := by
  have hv := abs_le.mpr (show -e ≤ g ∧ g ≤ e from
    ⟨hg.1,hg.2.trans (b.order.trans b.last.2).le⟩)
  have h : 0 ≤ P.value r δ g 0 := by
    rcases hg.2.eq_or_lt with h|h
    · rw [h,b.connection]
    exact (b.before_birth ⟨hg.1,h⟩).le
  obtain ⟨u,hu,hp⟩ := b.positive_tip hv h
  have hx := b.between hv hu
  have hh := (b.outer hv).mono (Ioo_subset_Ioo le_rfl hx.2.le)
  obtain ⟨y,hy,hz,hd,h₁⟩ := hh.up hx.1
    (b.interval_c hv (b.cuts _ hv).mark.le hx.2) (b.cut_neg hv)
    (hp _ (left_mem_Ico.mpr hx.2))
  have hy' := (Ioo_subset_Ioo le_rfl hx.2.le) hy
  refine ⟨y,hy',b.outside_simple hv hy' hz hd.ne',?_⟩
  intro x hx' hz'
  rcases lt_or_ge x (P.height r δ g u) with h|h
  · exact h₁ x ⟨hx'.1,h⟩ hz'
  exact ((hp _ ⟨h,hx'.2⟩).ne' hz').elim

end Route
end Setup
end CrossZero.Transition
