module

public import CrossZero.PathTube

@[expose] public section

/-! Enumeration of all periodic images in the tube. The same
formula covers both thresholds and their one-sided intervals. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Transition
open Horizontal UpperArc
variable {a c h r v t y u g δ s β ε γ ξ θ Q : ℝ} {p : Settings}
open Saddle
variable {x : Full} {z : Arg}

def Listed {X : Type*} (i j g : ℝ) (l m u d Γ : X) :=
  Γ = l ∨ g < j ∧ Γ = m ∨ g ∈ Ioo i j ∧ Γ = u ∨ g = j ∧ Γ = d

namespace Setup

variable {P : Setup} {A η e : ℝ}
variable {i j m : ℝ}
variable {M : ℝ}


namespace Route
variable (b : P.Route A η s e M ε r δ i j m)
include b

lemma first_pair (hg : g ∈ Icc (-e) i)
    (hy : y ∈ Ioo (P.height r δ g s) (P.height r δ g 0)) (hz : (P.family r δ g).f y = 0) :
    y = P.mid s m r δ g := by
  have h : g ∈ Ico (-e) j := ⟨hg.1,hg.2.trans_lt b.order⟩
  have he := (b.two hg).spec.2.2
  exact (he _ hy hz).trans (he _ (b.mid_inside h) (b.mid_spec h).2.root.2.2).symm

theorem heights (hg : |g| ≤ e) (hy : M < y) (hr : (P.family r δ g).root y) :
    Listed i j g (P.low M s r δ g) (P.mid s m r δ g) (P.high m r δ g) (P.height r δ j m) y := by
  have hz := hr.2.2
  rcases lt_trichotomy y (P.height r δ g s) with h|h|h
  · exact Or.inl ((b.inner hg).spec.2.2 _ ⟨hy,h⟩ hz)
  · exact ((b.cut_neg hg).ne (h ▸ hz)).elim
  right
  have hx : y ∈ Ioo (P.height r δ g s) (P.height r δ g 0) :=
    ⟨h,(b.cuts _ hg).ceiling _ hr.1⟩
  rcases lt_trichotomy g j with h'|h'|h'
  · rcases le_or_gt g i with hi|hi
    · exact Or.inl ⟨h',b.first_pair ⟨(abs_le.mp hg).1,hi⟩ hx hz⟩
    have h₀ : g ∈ Ico (-e) j := ⟨(abs_le.mp hg).1,h'⟩
    rcases lt_trichotomy y (P.height r δ g m) with ho|ho|ho
    · exact Or.inl ⟨h',(b.mid_single h₀).spec.2.2 _ ⟨h,ho⟩ hz⟩
    · exact ((b.mid_pos h₀).ne' (ho ▸ hz)).elim
    exact Or.inr (Or.inl ⟨⟨hi,h'⟩,(b.last_single ⟨hi,h'⟩).spec.2.2 _ ⟨ho,hx.2⟩ hz⟩)
  · subst g
    exact Or.inr (Or.inr ⟨rfl,b.fold.2.2 _ hx hz⟩)
  exact ((b.after_fold ⟨h',(abs_le.mp hg).2⟩ hx).ne hz).elim

lemma first_order (hg : g ∈ Ico (-e) j) :
    Qmax (P.images r δ (P.low M s r δ) g) < Qmax (P.images r δ (P.mid s m r δ) g) := by
  obtain ⟨hl,hl'⟩ := b.low_spec (b.mid_bound hg)
  obtain ⟨hm,hm'⟩ := b.mid_spec hg
  exact hl'.spec.2.2.trans_lt ((hl.2.trans hm.1).trans_eq hm'.spec.2.2.symm)

lemma outer_order (hg : g ∈ Ioo i j) :
    Qmax (P.images r δ (P.mid s m r δ) g) < Qmax (P.images r δ (P.high m r δ) g) := by
  obtain ⟨hl,hl'⟩ := b.mid_spec (b.ml hg)
  obtain ⟨hm,hm'⟩ := b.high_spec hg
  exact hl'.spec.2.2.trans_lt ((hl.2.trans hm.1).trans_eq hm'.spec.2.2.symm)

lemma last_order :
    Qmax (P.images r δ (P.low M s r δ) j) < Qmax (P.merger j m r δ) := by
  obtain ⟨hl,hl'⟩ := b.low_spec b.right_bound
  exact hl'.spec.2.2.trans_lt ((hl.2.trans (b.between b.right_bound b.middle).1).trans_eq
    b.merger_max.symm)

end Route
variable {ρ : ℝ}
namespace Tube
variable (b : P.Tube A η s e M ε r δ i j m ρ ξ)
include b

lemma exhaust (hg : |g| ≤ e) (Γ : Orbit) (hp : IsPeriodicOrbit (P.family r δ g).field Γ)
    (ht : InTube H ρ Γ) :
    Listed i j g (P.images r δ (P.low M s r δ) g) (P.images r δ (P.mid s m r δ) g)
      (P.images r δ (P.high m r δ) g) (P.merger j m r δ) Γ := by
  obtain ⟨hy,hr,he⟩ := (b.range _ hg).covers Γ hp ht
  rcases b.heights hg hy hr with h|⟨h,hh⟩|⟨h,hh⟩|⟨h,hh⟩
  · exact Or.inl (he.trans (congrArg _ h))
  · exact Or.inr (Or.inl ⟨h,he.trans (congrArg _ hh)⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h,he.trans (congrArg _ hh)⟩))
  subst g
  exact Or.inr (Or.inr (Or.inr ⟨rfl,he.trans (congrArg _ hh)⟩))

lemma near (hg : |g| ≤ e) (Γ : Orbit) (hp : IsPeriodicOrbit (P.family r δ g).field Γ)
    (ht : InTube H ρ Γ) : cycleHausdorffDist Γ H < ξ := by
  obtain ⟨hy,hr,he⟩ := (b.range _ hg).covers Γ hp ht
  rw [he]
  exact ((b.range _ hg).inside _ hy hr).2

lemma contained (hg : |g| ≤ e) (Γ : Orbit)
    (h : Listed i j g (P.images r δ (P.low M s r δ) g) (P.images r δ (P.mid s m r δ) g)
      (P.images r δ (P.high m r δ) g) (P.merger j m r δ) Γ) :
    IsPeriodicOrbit (P.family r δ g).field Γ ∧ InTube H ρ Γ := by
  have hi := (b.range _ hg).inside
  have hc := (b.cuts _ hg).mark
  rcases h with rfl|⟨h,rfl⟩|⟨h,rfl⟩|⟨rfl,rfl⟩
  · obtain ⟨hl,hl'⟩ := b.low_spec hg
    exact ⟨hl'.spec.1.1,(hi _ hl.1 hl'.root).1⟩
  · obtain ⟨hm,hm'⟩ := b.mid_spec (g := g) ⟨(abs_le.mp hg).1,h⟩
    exact ⟨hm'.spec.1.1,(hi _ (hc.trans hm.1) hm'.root).1⟩
  · exact ⟨(b.high_spec h).2.spec.1.1,(hi _ (hc.trans (b.high_inside h).1)
      (b.high_spec h).2.root).1⟩
  exact ⟨b.nondegenerate_fold.1.1,(hi _ b.fold_height b.merger_root).1⟩

end Tube
end Setup
end CrossZero.Transition
