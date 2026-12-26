module

public import CrossZero.CornerPhysical

@[expose] public section

/-! A decreasing normalized derivative on the final interval
suffices even when the cut lies outside that interval. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Corner
variable {D q F T : ℝ → ℝ} {β l r t u s V W : ℝ}

lemma last_rising (hb : 0 < β) (hl : l ≤ t) (hz : D (q t) = 0)
    (hc : ContinuousOn D (Icc (q t) (q l)))
    (hq : ∀ u ∈ Icc l t, deriv q u < 0)
    (hu : ∀ u ∈ Icc l t, UnitSlope D q F u ∧ deriv F u < 0) :
    CriticalLast D β (q l) (q t) := by
  have ht := right_mem_Icc.mpr hl
  obtain ⟨hh,hd⟩ := hu t ht
  rcases lt_or_ge (F t) 0 with hf|hf
  · exact Or.inl (mul_neg_of_pos_of_neg hb (hh.neg hf))
  have hm : StrictAntiOn F (Icc l t) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun _ hx => (differentiableAt_of_deriv_ne_zero (hu _ hx).2.ne).continuousAt.continuousWithinAt)
      (fun _ hx => (hu _ (interior_subset hx)).2)
  have hq' : ContinuousOn q (Icc l t) :=
    fun _ hx => (differentiableAt_of_deriv_ne_zero (hq _ hx).ne).continuousAt.continuousWithinAt
  have hv : StrictMonoOn D (Icc (q t) (q l)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hc
    rw [interior_Icc]
    intro x hx
    obtain ⟨u,hx',rfl⟩ := intermediate_value_Icc' hl hq' (Ioo_subset_Icc_self hx)
    have hut := hx'.2.lt_of_ne fun he => hx.1.ne (congrArg q he.symm)
    exact (hu _ hx').1.pos (hf.trans_lt (hm hx' ht hut))
  refine Or.inr ⟨(hh.regular_or_min (hq _ ht) hd).imp_right (fun h => ⟨hb.le,h⟩),?_⟩
  intro y hy
  exact (hz.symm.trans_lt (hv (left_mem_Icc.mpr (hy.1.le.trans hy.2))
    (Ioc_subset_Icc_self hy) hy.1)).ne'

end CrossZero.UpperArc.Corner

namespace CrossZero.UpperArc.Corner
open Horizontal Fiber Saddle Peak
variable {c s t u v a w κ y β : ℝ} {p : Settings} {x : Family} {z : Zoom}
variable {K : Set BasePoint} {N : ℕ} {b : Chart K (8+1)} {W : Weight b (N+1)}
namespace Pair
variable {ε l r : ℝ} {h : Pair W c v}

lemma Band.outer_tail (hb : h.Band z ε) (hi : h.Interval z ε s u)
    (hp : 0 < (UpperArc.field c z).signedPhase)
    (ho : OpenSpan (UpperArc.field c z) s u)
    (hz : (UpperArc.field c z).D 1 s = 0)
    (ha : ∀ y ∈ Ioo 0 ε, h.valid (atTime z y) → h.outerRow (atTime z y)) :
    CriticalLast ((UpperArc.field c z).D 1) (UpperArc.field c z).signedPhase u s := by
  obtain ⟨l,hl,t,ht,rfl,rfl,he⟩ := hi
  have sub : Icc l t ⊆ h.range z ε := Icc_subset_Ioo hl.1 ht.2
  refine last_rising (F := fun y => h.outerF (atTime z y)) hp he hz
    (fun _ hy => ((ho.2 _ hy).D_smooth 1).here.continuousAt.continuousWithinAt)
    (fun _ hy => hb.slope (sub hy)) ?_
  intro y hy
  exact ha y ⟨(le_max_left ..).trans_lt (sub hy).1,(sub hy).2⟩ (hb.valid hl ht ho.right.passes hy)

end Pair
end CrossZero.UpperArc.Corner
