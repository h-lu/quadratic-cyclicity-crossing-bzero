module

public import CrossZero.AnchorDescent

@[expose] public section

/-! Existence and uniqueness inside the closed shooting rectangle. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Cusp.Anchor
open Horizontal UpperArc UpperArc.Peak
open Transition (uL uR L_pos R_pos μ)
variable {β γ h s t l u δ ε M : ℝ} {p : Settings} {z : Zoom}
  {ι : Type*} {F : Filter ι} {Z : ι → Zoom} {T H B D : ι → ℝ}
variable {B₀ : ℝ} {N J : ℕ} {b : Chart (outer B₀) (8+1)} {w : Weight b (N+1)}
  {c v a : ℝ} {f : Shot w c v 1 J} {g : Shot w c v (-1) J}
open Mixed
variable {σ : Space → ℝ} {x : Plane} {n : ℕ}
variable {η : ℝ → ℝ}

namespace Rectangle
variable (r : Rectangle f g σ h l u ε M n)
include r

lemma one_time (q : Curve f σ h l u n η) :
    ∃! t, t ∈ band n h ∧ test f σ h η t = 0 := by
  have hi (t : ℝ) (ht : t ∈ band n h) := r.inside (t,η t) ⟨ht,Ioo_subset_Icc_self (q.point t ht).1⟩
  have hc : ContinuousOn (test f σ h η) (band n h) := by
    intro t ht
    exact (hi t ht).1.score_c.continuousAt.comp_continuousWithinAt
      (f := fun s => (s,η s)) (continuousWithinAt_id.prodMk (q.cont t ht))
  have hl : 0 < test f σ h η (h^3) :=
    (hi _ (left_mem_Icc.mpr r.length.le)).2.2.2.1 rfl
  have hu : test f σ h η (last n h) < 0 :=
    (hi _ (right_mem_Icc.mpr r.length.le)).2.2.2.2 rfl
  have hd (s) (hs : s ∈ band n h) (he : test f σ h η s = 0) :
      ∃ d < (0:ℝ), HasDerivAt (test f σ h η) d s := by
    have ha : s ∈ Ioo (h^3) (last n h) :=
      ⟨hs.1.lt_of_ne (by rintro rfl;exact hl.ne' he),
       hs.2.lt_of_ne (by rintro rfl;exact hu.ne he)⟩
    exact at_zero (hi s hs).1 (q.smooth s ha) ((eventually_mem_set.mpr
      (Icc_mem_nhds ha.1 ha.2)).mono fun t ht => (q.point t ht).2) he
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' r.length.le hc
    (show (0:ℝ) ∈ Icc (test f σ h η (last n h)) (test f σ h η (h^3)) from ⟨hu.le,hl.le⟩)
  exact ⟨t,⟨ht,he⟩,fun _ hs => le_antisymm
    (not_lt.mp (decreasing_zeros hc hd ht hs.1 he hs.2))
    (not_lt.mp (decreasing_zeros hc hd hs.1 ht hs.2 he))⟩

end Rectangle

def Node (f : Shot w c v 1 J) (σ : Space → ℝ) (h l u : ℝ) (n : ℕ) (x : Plane) :=
  x ∈ band n h ×ˢ Icc l u ∧ eqD f σ h x = 0 ∧ score f σ h x = 0

def dataAt (f : Shot w c v 1 J) (σ : Space → ℝ) (h : ℝ) (x : Plane) :=
  vars (P c σ h x) (Q f σ h x)

namespace Rectangle
variable (r : Rectangle f g σ h l u ε M n)
include r

lemma one_node : ∃! x, Node f σ h l u n x := by
  obtain ⟨η,q⟩ := r.curve
  obtain ⟨t,⟨ht,he⟩,hu⟩ := r.one_time q
  refine ⟨(t,η t),⟨⟨ht,Ioo_subset_Icc_self (q.point t ht).1⟩,(q.point t ht).2,he⟩,?_⟩
  rintro ⟨s,β⟩ ⟨⟨hs,hb⟩,hz,hi⟩
  have hh : β = η s := q.unique _ hs _ hb hz
  subst β
  rw [hu s ⟨hs,hi⟩]

lemma inRange (hx : Node f σ h l u n x) : InRange ε M (anchor h) (dataAt f σ h x) := by
  obtain ⟨hp,hε,hM,_⟩ := r.inside x hx.1
  exact ⟨hε,hM,hp.triple hx.2.1 hx.2.2⟩

lemma unique (all : ∀ y, InRange ε M (anchor h) y →
    ∃ x, Node f σ h l u n x ∧ dataAt f σ h x = y) : Unique ε M (anchor h) := by
  obtain ⟨x,hx,hu⟩ := r.one_node
  refine ⟨_,r.inRange hx,?_⟩
  intro y hy
  obtain ⟨x',hx',rfl⟩ := all _ hy
  rw [hu x' hx']

end Rectangle
end CrossZero.Cusp.Anchor
