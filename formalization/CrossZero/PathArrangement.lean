module

public import CrossZero.PathEnclosure

@[expose] public section

/-! Geometric meaning of the branches, including both endpoints. -/
noncomputable section
open Filter Set Topology
namespace CrossZero.Transition
variable {p : Params} {Γ Λ : Orbit} {F : ℝ → Params} {L M U : ℝ → Orbit} {D S : Orbit}
    {z : Plane} {i j e ρ ξ h δ B : ℝ}

structure Arrangement (e i j : ℝ) (L M U : ℝ → Orbit) (D S : Orbit) : Prop where
  first : ∀ B ∈ Ico (-e) j, Encloses (M B) (L B)
  next : ∀ B ∈ Ioo i j, Encloses (U B) (M B) ∧ Encloses (U B) (L B)
  birth : Encloses S (M i) ∧ Encloses S (L i)
  fold : Encloses D (L j)

namespace Scenario
variable (d : Scenario F ρ ξ e i j L M U D S z)
    (hξ : ξ ≤ captureRadius 64) (hr : ∀ B, |B| ≤ e → Positioned (F B))
include d hξ hr

lemma high {Γ : Orbit} (hb : |B| ≤ e) (h : Listed i j B (L B) (M B) (U B) D Γ) :
    IsPeriodicOrbit (F B).field Γ ∧ 4 < Qmax Γ := by
  obtain ⟨hp,ht⟩ := (d.exactly _ hb Γ).mpr h
  exact ⟨hp,(hr B hb).high hp ((d.near _ hb _ hp ht).trans_le hξ)⟩

lemma inside {Γ Λ : Orbit} (hb : |B| ≤ e)
    (hg : Listed i j B (L B) (M B) (U B) D Γ) (hl : Listed i j B (L B) (M B) (U B) D Λ)
    (he : Qmax Γ < Qmax Λ) : Γ ⊆ filling Λ ∧ Encloses Λ Γ := by
  obtain ⟨hp,hq⟩ := d.high hξ hr hb hg
  exact inside_of_height (hr B hb).2 hp (d.high hξ hr hb hl).1 hq he

lemma born_around {V : ℝ → Orbit} (hv : IsPeriodicOrbit (F i).field (V i))
    (hc : Approaches V (𝓝[>] i) (V i))
    (h : ∀ B ∈ Ioo i j, Listed i j B (L B) (M B) (U B) D (V B) ∧
      Qmax (V B) < Qmax (U B)) : Encloses S (V i) := by
  apply encloses_limit (F := F) d.compact (d.loop.disjoint hv) d.birth_both hc
  filter_upwards [Ioo_mem_nhdsGT d.order] with B hb
  have hg := abs_le.mpr ⟨(d.birth.1.trans hb.1).le,(hb.2.trans d.fold.2).le⟩
  have hu : Listed i j B (L B) (M B) (U B) D (U B) := Or.inr (Or.inr (Or.inl ⟨hb,rfl⟩))
  obtain ⟨hp,hq⟩ := d.high hξ hr hg hu
  exact ⟨(d.high hξ hr hg (h B hb).1).1.nonempty,hp,
    hp.q_pos_of_high (hp.above_iff.mpr (by linarith)),
    (d.inside hξ hr hg (h B hb).1 hu (h B hb).2).1⟩

lemma arrangement : Arrangement e i j L M U D S := by
  have hm (B) (hb : B ∈ Ioo i j) : B ∈ Ico (-e) j := ⟨(d.birth.1.trans hb.1).le,hb.2⟩
  have hi : i ∈ Ico (-e) j := ⟨d.birth.1.le,d.order⟩
  have he : i ∈ Icc (-e) e := ⟨hi.1,(hi.2.trans d.fold.2).le⟩
  have hj : |j| ≤ e := abs_le.mpr ⟨(d.birth.1.trans d.order).le,d.fold.2.le⟩
  refine ⟨?_,?_,⟨?_,?_⟩,(d.inside hξ hr hj (Or.inl rfl)
    (Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩))) d.last).2⟩
  · intro B hb
    have hg := abs_le.mpr ⟨hb.1,(hb.2.trans d.fold.2).le⟩
    exact (d.inside hξ hr hg (Or.inl rfl) (Or.inr (Or.inl ⟨hb.2,rfl⟩)) (d.first _ hb)).2
  · intro B hb
    have hg := abs_le.mpr ⟨(hm B hb).1,(hb.2.trans d.fold.2).le⟩
    have hu : Listed i j B (L B) (M B) (U B) D (U B) := Or.inr (Or.inr (Or.inl ⟨hb,rfl⟩))
    exact ⟨(d.inside hξ hr hg (Or.inr (Or.inl ⟨hb.2,rfl⟩)) hu (d.next _ hb)).2,
      (d.inside hξ hr hg (Or.inl rfl) hu ((d.first _ (hm _ hb)).trans (d.next _ hb))).2⟩
  · refine d.born_around hξ hr (d.middle.simple _ hi).1.1
      ((d.middle.images _ hi).mono_left ?_) fun B hb =>
        ⟨Or.inr (Or.inl ⟨hb.2,rfl⟩),d.next B hb⟩
    exact le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
      ((eventually_mem_set.mpr (Ioo_mem_nhdsGT d.order)).mono fun _ hg => hm _ hg))
  refine d.born_around hξ hr (d.inner.simple _ he).1.1 ((d.inner.images _ he).mono_left ?_)
    fun B hb => ⟨Or.inl rfl,(d.first _ (hm _ hb)).trans (d.next _ hb)⟩
  exact le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
    ((eventually_mem_set.mpr (Ioo_mem_nhdsGT d.order)).mono
      fun _ hg => ⟨(hm _ hg).1,(hg.2.trans d.fold.2).le⟩))

end Scenario
end CrossZero.Transition
