module

public import CrossZero.LoopPast

@[expose] public section

/-! Recover the whole image of a transit in the original clock.
The expanding coordinate spans the interval to the exit. The
contracting coordinate never exceeds its incoming value. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff unitInterval
namespace CrossZero.UpperArc.Peak.Frame
open Horizontal Transition
variable {a c U ε : ℝ} {e : Cap c a} {p : Settings} {J : ℕ}
    {x : Family} (u : Frame e)

open Fiber

structure Passage (p : Settings) (U l w : ℝ) (S : Orbit) : Prop where
  inside : ∀ z ∈ S, ∃ t ∈ Icc 0 U, ∃ v ∈ Icc 0 w, z = u.state (p,t,v)
  covers : ∀ t ∈ Icc 0 U, ∃ v ∈ Icc 0 w, u.state (p,max t l,v) ∈ S

variable {u} {l w b : ℝ}

lemma flow_segment {L V K : ℝ → ℝ}
    (h : ∀ t ∈ I, 0 < L t ∧ 0 < V t ∧ 0 < K t ∧ ContinuousAt K t ∧
      u.Safe (p,L t,V t) ∧ HasDerivAt L (K t*L t) t ∧
      HasDerivAt V (-K t*u.rate (p,L t,V t)*V t) t) :
    u.Passage p (L 1) (L 0) (V 0) ((fun t => u.state (p,L t,V t)) '' I) := by
  have hc : ContinuousOn L I := fun t ht => (h t ht).2.2.2.2.2.1.continuousAt.continuousWithinAt
  have hl : MonotoneOn L I := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => K t*L t) (convex_Icc ..) hc
      (fun t ht => (h t (interior_subset ht)).2.2.2.2.2.1.hasDerivWithinAt)
    intro t ht
    obtain ⟨h1,_,h3,_⟩ := h t (interior_subset ht)
    exact (mul_pos h3 h1).le
  have hv : AntitoneOn V I := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun t => -K t*u.rate (p,L t,V t)*V t) (convex_Icc ..)
      (fun t ht => (h t ht).2.2.2.2.2.2.continuousAt.continuousWithinAt)
      (fun t ht => (h t (interior_subset ht)).2.2.2.2.2.2.hasDerivWithinAt)
    intro t ht
    obtain ⟨_,h2,h3,_,hs,_⟩ := h t (interior_subset ht)
    rw [neg_mul,neg_mul]
    exact neg_nonpos.mpr (mul_pos (mul_pos h3 hs.2.1) h2).le
  have hb t (ht : t ∈ I) : V t ∈ Icc 0 (V 0) :=
    ⟨(h t ht).2.1.le,hv (left_mem_Icc.mpr zero_le_one) ht ht.1⟩
  constructor
  · rintro _ ⟨s,hs,rfl⟩
    exact ⟨L s,⟨(h s hs).1.le,hl hs (right_mem_Icc.mpr zero_le_one) hs.2⟩,
      V s,hb s hs,rfl⟩
  intro t ht
  have hx : max t (L 0) ∈ Icc (L 0) (L 1) :=
    ⟨le_max_right ..,max_le ht.2 (hl (left_mem_Icc.mpr zero_le_one)
      (right_mem_Icc.mpr zero_le_one) zero_le_one)⟩
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc zero_le_one hc hx
  exact ⟨V s,hb s hs,s,hs,by simp only [he]⟩

theorem passage_of_flight (hc : 0 < c) (hm : 0 < p.m)
    (h : Ramified.Flight u.rate u.Safe p (l,w) (U,b)) :
    ∃ S, AboveTrace (p.actual c).field (u.state (p,l,w)) (u.state (p,U,b)) S ∧
      u.Passage p U l w S := by
  obtain ⟨L,V,k,h₀,h₁,hh⟩ := h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj h₀
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj h₁
  let z := fun t => (p,L t,V t)
  let w := fun t => k t*((c*p.m)/u.duration (z t))
  let γ := fun t => u.state (z t)
  have hz (t) (ht : t ∈ I) : HasDerivAt z (k t • u.direction (z t)) t := by
    have h' := hh t ht
    apply ((hasDerivAt_const t p).prodMk (h'.2.2.2.2.2.1.prodMk h'.2.2.2.2.2.2)).congr_deriv
    simp only [direction,z,Prod.smul_mk,smul_zero,smul_eq_mul]
    congr 2
    ring
  have hv t ht := (hh t ht).2.2.2.2.1.1
  have hw (t) (ht : t ∈ I) : 0 < w t :=
    mul_pos (hh _ ht).2.2.1 (div_pos (mul_pos hc hm) (hv _ ht).2.1)
  have hcw : ContinuousOn w I := by
    intro t ht
    have hi := hh t ht
    exact (hi.2.2.2.1.mul (continuousAt_const.div
      ((hv _ ht).2.2.1.comp (f := z) (hz t ht).continuousAt) (hv _ ht).2.1.ne')).continuousWithinAt
  have hd (t) (ht : t ∈ I) : HasDerivAt γ (w t • (p.actual c).field.eval (γ t)) t := by
    have hj := (hv t ht).2.2.2 hm
    have hh' := (jet_scale hj (k t)).along (γ := z) (hz t ht)
    rw [smul_smul] at hh'
    exact hh'
  obtain ⟨R,hR,η,hη,ha,hb,he,hf⟩ := Saddle.reclock_image hw hcw hd
  refine ⟨γ '' I,⟨R,hR,η,hη,ha,hb,?_,he.symm⟩,flow_segment hh⟩
  intro t ht
  obtain ⟨s,hs,hs',_⟩ := hf t ht
  rw [hs']
  unfold γ state lift
  rw [original_q,one_lt_div (pow_pos (mul_pos hc hm) 2)]
  exact (hv s hs).1

end CrossZero.UpperArc.Peak.Frame
