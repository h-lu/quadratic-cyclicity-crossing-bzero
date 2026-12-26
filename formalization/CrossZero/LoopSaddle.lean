module

public import CrossZero.LoopJoin

@[expose] public section

attribute [local instance 2000] CrossZero.q₀._proof_1

/-! The top endpoint is the unique equilibrium above q=4.
The Jacobian determinant is computed in the original coordinates. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.Transition
open Saddle
variable {X : QuadField} {S T : Orbit} {p : Params} {z w b : Plane}
variable {v t u h a c ε Q : ℝ} {γ η : ℝ → Plane}

def UpperSaddle (X : QuadField) (z : Plane) :=
  4 < q z ∧ X.eval z = 0 ∧ (X.jacobian z).det < 0 ∧
  ∀ w, 4 ≤ q w → X.eval w = 0 → w = z

lemma turn_det (p : Params) (hq : 0 < Q) :
    (p.field.jacobian (upperTurn p.δ Q)).det =
      Q*p.revSlope Q⁻¹-2*p.Gq Q := by
  simp [Matrix.det_fin_two,QuadField.jacobian,Params.field,Y,chartField,
    upperTurn,Params.revSlope,Params.Gq,G]
  field_simp
  ring

lemma turn_unique (hs : StrictAntiOn p.revG (Icc 0 (1/4))) (hq : 4 < Q) (hg : p.Gq Q = 0)
    (hw : 4 ≤ q w) (he : p.field.eval w = 0) : w = upperTurn p.δ Q := by
  have hh {x : ℝ} (hx : 4 ≤ x) : x⁻¹ ∈ Icc (0:ℝ) (1/4) :=
    ⟨inv_nonneg.mpr (by linarith),by rw [← one_div];exact one_div_le_one_div_of_le (by norm_num) hx⟩
  have hp : 0 < q w := by linarith
  have hv : speed p.δ w = 0 := by
    rw [Params.field,Y_eval] at he
    exact congrArg Prod.snd he
  have hm : p.Gq (q w) = 0 := (p.on_turn hp.ne' hv).symm.trans (congrArg Prod.fst he)
  have heq : q w = Q := by
    apply inv_injective
    apply hs.injOn (hh hw) (hh hq.le)
    rw [p.revG_eq hp,p.revG_eq (show 0 < Q by linarith),hm,hg,zero_div,zero_div]
  rw [← heq]
  exact Prod.ext ((eq_div_iff hp.ne').mpr (eq_neg_of_add_eq_zero_left hv))
    (by simp [upperTurn,q])

lemma saddle_near : ∀ᶠ p : Params in 𝓝 0, ∀ Q, 4 < Q → p.Gq Q = 0 →
    UpperSaddle p.field (upperTurn p.δ Q) := by
  have he : ∀ᶠ p : Params in 𝓝 0, ∀ t ∈ Icc (0:ℝ) (1/4), p.revSlope t < 0 := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    have hc : Continuous (fun z : Params × ℝ => z.1.revSlope z.2) := by
      unfold Params.revSlope Params.B Params.α Params.b Params.δ;fun_prop
    have h : (0:Params).revSlope t < 0 := by
      simp [Params.revSlope,Params.B,Params.α,Params.b,Params.δ]
      linarith [ht.2]
    exact (hc.continuousAt (x := ((0:Params),t))).eventually_lt continuousAt_const h
  filter_upwards [he,Params.eventually_revG] with p hp ha Q hq hg
  have h₀ : 0 < Q := by linarith
  refine ⟨by rwa [q_upperTurn],by rw [p.eval_turn h₀.ne',hg];rfl,?_,
    fun _ => turn_unique ha hq hg⟩
  rw [turn_det p h₀,hg,mul_zero,sub_zero]
  exact mul_neg_of_pos_of_neg h₀ (hp _ ⟨by positivity,by rw [← one_div];exact one_div_le_one_div_of_le (by norm_num) hq.le⟩)

end CrossZero.Transition
