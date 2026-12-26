module

public import CrossZero.InverseFactor

@[expose] public section

/-! Equation (2.8) in the original coordinates. The polynomial
inverse integrating factor avoids any choice of branch of a
logarithm or power along the two flights. -/
noncomputable section
open Set Filter Topology
namespace CrossZero

lemma q₀_pos (k : ℝ) : 0 < q₀ k := by unfold q₀; positivity

lemma q₀_identity {k : ℝ} (h : 0 ≤ 1+4*k) : q₀ k * (1 + k*q₀ k) = 1 := by
  unfold q₀
  field_simp
  nlinarith [Real.sq_sqrt h]

lemma Bstar_identity {k : ℝ} (h : 0 < 1+4*k) :
    Bstar k * (1 + 2*(k*q₀ k)) = k*q₀ k := by
  have hs := Real.sqrt_pos.mpr h
  have hd : 0 < 2-q₀ k := by
    unfold q₀
    exact sub_pos.mpr ((div_lt_iff₀ (by positivity)).mpr (by linarith))
  unfold Bstar
  field_simp
  linarith [q₀_identity h.le]

namespace Params

variable {p : Params} {Q v : ℝ}

def lvFactor (p : Params) (v : ℝ) (z : Plane) :=
  q z * ((1+v*q z)^2 + p.b*z.1*(1+v*q z) + p.B*z.1^2)

lemma div_eval (p : Params) (σ : ℝ) (z : Plane) :
    (σ • p.field).div z = σ * (p.b+p.α*q z+(1+2*p.B)*z.1) := by
  change ((σ * (p.b+p.α) + 2 * (σ * ((1+(2*p.B-1))/2)) * z.1 + (σ * p.α) * z.2) +
    (σ * 0 + (σ * 1) * z.1 + 2 * (σ * 0) * z.2)) = _
  unfold q
  ring

set_option maxHeartbeats 1500000 in
theorem lvFactor_spec (hk : p.k = v*(1+v)) (hB : p.B*(1+2*v) = v)
    (ha : p.α = -p.b*(1+v)) (hδ : p.δ = 0) :
    InverseFactor p.field (p.lvFactor v) := by
  refine ⟨by unfold lvFactor; fun_prop,?_⟩
  intro σ γ t hd
  have hx := deriv_x hd
  have hq : HasDerivAt (fun s => q (γ s)) ((σ • p.field).eval (γ t)).2 t :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd).const_add 1
  rw [QuadField.eval_smul,field,Y_eval] at hx hq
  simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,hδ,add_zero] at hx hq
  have hr := (hq.const_mul v).const_add 1
  have hh := hq.mul (((hr.pow 2).add ((hx.const_mul p.b).mul hr)).add
    ((hx.pow 2).const_mul p.B))
  refine hh.congr_deriv ?_
  rw [div_eval,hk,ha]
  simp only [lvFactor,Pi.add_apply,Pi.pow_apply,Pi.mul_apply]
  linear_combination -σ * (q (γ t))^2 * (γ t).1 * (p.b*(γ t).1+2*q (γ t)*v+2) * hB

theorem lvFactor_pos (hk : p.k = v*(1+v)) (hδ : p.δ = 0) (hr : p.regular Q) :
    0 < p.lvFactor v (upperTurn p.δ Q) := by
  have he : p.Gq Q = (1+v*Q)*(1-(1+v)*Q) := by
    simp only [Gq,G,hδ,hk]
    ring
  have hn : 1+v*Q ≠ 0 := by
    intro hz
    have hu := hr.2
    rw [he,hz,zero_mul] at hu
    exact lt_irrefl _ hu
  simpa [lvFactor,q_upperTurn,show (upperTurn p.δ Q).1 = 0 by simp [upperTurn,hδ]] using
    mul_pos hr.1 (sq_pos_of_ne_zero hn)

theorem separable_identity (hk : 0 < 1 + 4*p.k)
    (hB : p.B = Bstar p.k) (hb : p.b = -p.α*q₀ p.k) (hδ : p.δ = 0)
    (ho : p.openTurn Q) (hf : p.f Q = 0) : p.FL =ᶠ[𝓝 Q] p.FR := by
  have he := q₀_identity hk.le
  have hk' : p.k = (p.k*q₀ p.k)*(1+p.k*q₀ p.k) := by
    rw [mul_assoc,he,mul_one]
  have hb' : p.α = -p.b*(1+p.k*q₀ p.k) := by
    rw [hb]
    linear_combination -p.α * he
  exact ho.factor_identity hf
    (lvFactor_spec hk' (by rw [hB]; exact Bstar_identity hk) hb' hδ)
    (lvFactor_pos hk' hδ ho.1)

end Params
end CrossZero
