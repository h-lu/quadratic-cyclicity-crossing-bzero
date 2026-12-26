module

public import CrossZero.AnchorAction

@[expose] public section

/-! A compact interval in the ordinary region traps all zeros of
the limiting action difference. The endpoint signs are exact. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Cusp.Anchor
open Horizontal UpperArc UpperArc.Peak
open Transition (uL uR L_pos R_pos μ)
variable {β γ h s t l u δ ε M : ℝ} {p : Settings} {z : Zoom}
  {ι : Type*} {F : Filter ι} {Z : ι → Zoom} {T H B D : ι → ℝ}

def Bracket (l u : ℝ) :=
  l < u ∧ l ∈ domain ∧ u ∈ domain ∧ 0 < difference l ∧ difference u < 0

lemma Bracket.interior (q : Bracket l u) {β : ℝ} (hb : β ∈ Icc l u) : β ∈ domain :=
  ⟨q.2.1.1.trans_le hb.1,hb.2.trans_lt q.2.2.1.2⟩

lemma Bracket.trap (q : Bracket l u) (hb : β ∈ domain) (he : difference β = 0) :
    β ∈ Ioo l u := by
  constructor
  · by_contra! h
    have hi := decreasing.antitoneOn hb q.2.1 h
    exact (hi.trans_eq he).not_gt q.2.2.2.1
  by_contra! h
  have hi := decreasing.antitoneOn q.2.2.1 hb h
  exact (he.symm.trans_le hi).not_gt q.2.2.2.2

lemma bracket : ∃ l u, Bracket l u := by
  let R := fun x => 1+x*(1/uR)
  let L := fun x => 1-x*(1/uL)
  have hr : R (-uR) = 0 := by
    dsimp [R];rw [neg_mul,mul_one_div,div_self R_pos.ne'];ring
  have hl : 0 < L (-uR) := by
    dsimp [L];rw [neg_mul,sub_neg_eq_add]
    exact add_pos one_pos (mul_pos R_pos (one_div_pos.mpr L_pos))
  have hR : Tendsto R (𝓝[>] (-uR)) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · rw [← hr]
      exact ((show Continuous R by unfold R;fun_prop).tendsto _).mono_left nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact hr.symm.trans_lt (add_lt_add_right (mul_lt_mul_of_pos_right
      (show -uR < x from hx) (one_div_pos.mpr R_pos)) _)
  have hL : ContinuousAt (fun x => Real.log (L x)+x*(1/uR)+x*(1/uL)) (-uR) :=
    ((((show Continuous L by unfold L;fun_prop).continuousAt.log hl.ne').add
      (continuousAt_id.mul continuousAt_const))).add (continuousAt_id.mul continuousAt_const)
  have hq := (Real.tendsto_log_nhdsGT_zero.comp hR).eventually
    (eventually_lt_atBot (Real.log (L (-uR))+-uR*(1/uR)+ -uR*(1/uL)-1))
  obtain ⟨x,hh,he,hx⟩ := (hq.and (((hL.eventually (lt_mem_nhds (sub_lt_self _ one_pos))).filter_mono
    nhdsWithin_le_nhds).and (eventually_mem_set.mpr (Ioo_mem_nhdsGT upper_point.1.1)))).exists
  have hg : x ∈ domain := ⟨hx.1,hx.2.trans upper_point.1.2⟩
  refine ⟨x,-μ,hx.2,hg,upper_point.1,?_,upper_point.2⟩
  have h₁ := Transition.primitive (regular_left hg.2) rfl
  have h₂ := Transition.primitive (regular_right hg.1) rfl
  change x^2*ordinaryValue (face x,uL) = -Real.log (L x)-x*(1/uL) at h₁
  change (-x)^2*ordinaryValue ((face x).flip,uR) = -Real.log (1- -x*(1/uR))- -x*(1/uR) at h₂
  rw [neg_sq,neg_mul,sub_neg_eq_add,sub_neg_eq_add] at h₂
  change _ = -Real.log (R x)+x*(1/uR) at h₂
  apply pos_of_mul_pos_right _ (sq_nonneg x)
  rw [difference,mul_sub,h₂,h₁]
  change Real.log (R x) < _ at hh
  linarith only [hh,he]

end CrossZero.Cusp.Anchor
