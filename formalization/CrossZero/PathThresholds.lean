module

public import CrossZero.PathExtrema

@[expose] public section

/-! Along the fixed perturbation, an endpoint equality occurs
strictly to the left of zero and a last interior contact strictly
to the right. All distances refer to one moving upper saddle. -/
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

lemma Fixed.decline (b : P.Fixed Q A η s e r δ)
    (ht : t ∈ Icc 0 s) (hi : -e ≤ i) (hj : j ≤ e) (hij : i < j)
    (h : P.value r δ i t ≤ 0) : P.value r δ j t < 0 := by
  have hg (x : ℝ) (hx : x ∈ Icc i j) : |x| ≤ e :=
    abs_le.mpr ⟨hi.trans hx.1,hx.2.trans hj⟩
  refine beyond (f := fun x => P.value r δ x t) hij ?_ h ?_
  · intro x hx
    exact (((b.joint ht (hg x hx) b.chosen').comp
      (f := fun x => (x,t)) (by fun_prop))).continuousWithinAt
  intro x hx hz
  obtain ⟨hd,hn⟩ := b.partial_g ht (hg x hx) hz
  exact ⟨_,hn,hd⟩

structure Landmarks (P : Setup) (Q A η s e r δ i j m : ℝ) : Prop
    extends P.Fixed Q A η s e r δ where
  birth : i ∈ Ioo (-e) 0
  last : j ∈ Ioo 0 e
  middle : m ∈ Ioo 0 s
  connection : P.value r δ i 0 = 0
  contact : P.value r δ j m = 0
  peak : ∀ u ∈ Icc 0 s, P.value r δ j u ≤ 0

lemma Fixed.thresholds (b : P.Fixed Q A η s e r δ) :
    ∃ i j m, P.Landmarks Q A η s e r δ i j m := by
  have he := b.width.1
  have hc : ContinuousOn (fun g => P.value r δ g 0) (Icc (-e) 0) := by
    intro g hg
    have h : |g| ≤ e := abs_le.mpr ⟨hg.1,hg.2.trans he.le⟩
    exact ((b.joint b.o h b.chosen').comp
      (f := fun g => (g,0)) (by fun_prop)).continuousWithinAt
  obtain ⟨i,hi,h₁⟩ := intermediate_value_Ioo' (neg_nonpos.mpr he.le) hc
    (show (0:ℝ) ∈ Ioo _ _ from ⟨b.negative,b.before⟩)
  obtain ⟨u,hu,hp⟩ := b.positive
  obtain ⟨j,hj,m,hm,h₂,h₃,_⟩ := last_nonneg (f := P.value r δ) he
    (fun g hg t ht => b.joint ht (by rw [abs_of_nonneg hg.1];exact hg.2) b.chosen')
    ⟨u,Ioo_subset_Icc_self hu,hp⟩ (fun _ ht => b.after ht)
  have h₄ : P.value r δ j 0 < 0 :=
    b.decline b.o (neg_nonpos.mpr he.le) hj.2.le hj.1 b.negative.le
  have h₅ : P.value r δ j s < 0 := b.below (by rw [abs_of_pos hj.1];exact hj.2.le)
  have h₆ : 0 < m := hm.1.lt_of_ne (by rintro rfl;exact h₄.ne h₂)
  have h₇ : m < s := hm.2.lt_of_ne (by rintro rfl;exact h₅.ne h₂)
  exact ⟨i,j,m,b,hi,hj,⟨h₆,h₇⟩,h₁,h₂,h₃⟩

namespace Landmarks
variable (b : P.Landmarks Q A η s e r δ i j m)
include b

lemma order : i < j := b.birth.2.trans b.last.1
lemma left_bound : |i| ≤ e := abs_le.mpr ⟨b.birth.1.le,(b.order.trans b.last.2).le⟩
lemma right_bound : |j| ≤ e := abs_le.mpr ⟨(b.birth.1.trans b.order).le,b.last.2.le⟩

lemma centre (hg : g ∈ Ico (-e) j) : 0 < P.value r δ g m := by
  by_contra! h
  exact (b.decline (Ioo_subset_Icc_self b.middle) hg.1 b.last.2.le hg.2 h).ne b.contact

lemma before_birth (hg : g ∈ Ico (-e) i) : 0 < P.value r δ g 0 := by
  by_contra! h
  exact (b.decline b.o hg.1 (b.order.trans b.last.2).le hg.2 h).ne b.connection

lemma after_birth (hg : g ∈ Ioc i e) : P.value r δ g 0 < 0 :=
  b.decline b.o b.birth.1.le hg.2 hg.1 b.connection.le

lemma beyond_last (hg : g ∈ Ioc j e) (ht : t ∈ Icc 0 s) : P.value r δ g t < 0 :=
  b.decline ht (b.birth.1.trans b.order).le hg.2 hg.1 (b.peak t ht)

lemma transverse : Dg P.F (atPath r m j δ) < 0 :=
  (b.partial_g (Ioo_subset_Icc_self b.middle) b.right_bound b.contact.le).2

end Landmarks
end Setup
end CrossZero.Transition
