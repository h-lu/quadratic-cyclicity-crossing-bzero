module

public import CrossZero.PathVelocity

@[expose] public section

/-! The right action drops strictly both away from the tip in t
and to the right in the physical parameter g. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Transition
open Horizontal UpperArc
variable {a b c h r v t y u g δ s β ε γ ξ θ Q : ℝ} {p : Settings}
open Saddle
variable {x : Full} {z : Arg}

lemma ordinary_drop (ho : Ordinary p y) (hu : y < u) :
    ordinaryValue (p,u) < ordinaryValue (p,y) := by
  have hy := ho.1
  have h₀ := one_div_pos.mpr (hy.trans hu)
  have h₁ := one_div_lt_one_div_of_lt hy hu
  have hm : StrictMonoOn (initial p) (Icc (1/u) (1/y)) := by
    have hd (t : ℝ) (ht : t ∈ Icc (1/u) (1/y)) : HasDerivAt (initial p) (inverseRate p t) t :=
      deriv_initial (h₀.le.trans ht.1) (fun s hs => ho.2 _ ⟨hs.1,hs.2.trans ht.2⟩)
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt) ?_
    intro t ht
    have h := interior_subset ht
    rw [(hd t h).deriv]
    exact div_pos (h₀.trans_le h.1) (ho.2 _ ⟨h₀.le.trans h.1,h.2⟩)
  exact hm (left_mem_Icc.mpr h₁.le) (right_mem_Icc.mpr h₁.le) h₁

namespace Setup
variable (P : Setup)

theorem edge_drop : ∀ᶠ s in 𝓝[>] (0:ℝ), P.AR ((0,s),0) < P.AR 0 := by
  have hc : Tendsto (fun t : ℝ => (Peak.ref (-1),t)) (𝓝[>] 0) (𝓝 (Peak.ref (-1),0)) :=
    tendsto_const_nhds.prodMk_nhds nhdsWithin_le_nhds
  filter_upwards [hc.eventually (P.j.f.smooth.continuousAt.eventually
    (lt_mem_nhds P.j.f.positive)),self_mem_nhdsWithin] with t ht hp
  have he : P.entranceR (atPath 0 t 0 0) =
      (0,rightP 0,P.j.L (Peak.ref (-1),t)) := by
    simp only [entranceR,coord_face,show swap (Peak.ref 1,t) = (Peak.ref (-1),t) from
      swap_limit _ _ _];rfl
  rw [show (0:Arg) = ((0,0),0) from rfl,P.AR_face]
  unfold AR
  rw [show (((0,t),0),0) = atPath 0 t 0 0 from rfl,he,Weight.finiteValue_zero]
  apply ordinary_drop right_ord
  rw [Peak.Shot.L,P.j.f.star0,neg_neg]
  exact lt_add_of_pos_right _ (mul_pos (P.j.weight_pos hp) ht)

lemma shift_drop : ∀ᶠ g in 𝓝[>] (0:ℝ), P.AR ((0,0),g) < P.AR 0 ∧
    P.AR 0 < P.AR ((0,0),-g) := by
  have hd := lastD_eq (n := 7) P.AR_smooth
  obtain ⟨h₂,h₁⟩ := Chords.signs_of_deriv_neg hd P.AR_deriv
  have hn : Tendsto Neg.neg (𝓝[>] (0:ℝ)) (𝓝[<] 0) := by
    simpa using (tendsto_neg_nhdsGT (a := (0:ℝ)))
  exact h₁.and (hn.eventually h₂)

end Setup
end CrossZero.Transition
