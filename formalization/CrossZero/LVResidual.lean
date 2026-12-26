module

public import CrossZero.CentralStrip
public import CrossZero.Centers

@[expose] public section

/-! Exact residual for a polynomial correction of the inverse integrating
factor on the Lotka–Volterra centre locus, allowing arbitrary drift. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.Params.LV

def locus (p : Params) (v : ℝ) : Prop :=
  p.k = v*(1+v) ∧ p.B*(1+2*v) = v ∧ p.α = -p.b*(1+v)

def aux (p : Params) := p.k*q₀ p.k

lemma aux_zero : aux 0 = 0 := by simp [aux,k]

lemma aux_cont : ContinuousAt aux 0 := by
  unfold aux k q₀
  fun_prop (disch := norm_num)

lemma locus_of_phase {p : Params} (hk : 0 < 1+4*p.k) (hp : p.phaseDefect = 0)
    (hα : p.α ≠ 0) : locus p (aux p) := by
  obtain ⟨hb,h⟩ := phaseDefect_zero_iff.mp hp
  have hB := h.resolve_left hα
  have he := q₀_identity hk.le
  unfold locus aux
  refine ⟨by rw [mul_assoc,he,mul_one],by rw [hB]; exact Bstar_identity hk,?_⟩
  rw [hb]
  linear_combination -p.α * he

def flat (p : Params) (v : ℝ) : Prop :=
  |v| ≤ 1/64 ∧ |p.B| ≤ 1/16 ∧ |p.b| ≤ 1/16 ∧ |p.δ| ≤ 1/64

lemma eventually_flat : ∀ᶠ p : Params in 𝓝 0, flat p (aux p) := by
  have hv := aux_cont.abs.eventually (gt_mem_nhds (show |aux 0| < 1/64 by rw [aux_zero]; norm_num))
  have hd := (show ContinuousAt (fun p : Params => |p.δ|) 0 by unfold δ; fun_prop).eventually
    (gt_mem_nhds (show |(0:Params).δ| < 1/64 by norm_num [δ]))
  filter_upwards [eventually_small,hv,hd] with p hs hv' hd'
  exact ⟨le_of_lt hv',hs.1,hs.2.2.2.1,le_of_lt hd'⟩

def s (v : ℝ) := max (-4*v) 0
def A (v u : ℝ) := 1-(1+v)*u
def U (v u : ℝ) := 1+v*u
def C (v : ℝ) := 1+2*v
def D (p : Params) := (1+2*p.B)⁻¹
def lin (p : Params) (v u : ℝ) := C v * u + D p
def adjust (p : Params) (v : ℝ) (z : Plane) := p.b * lin p v (q z) - s v * z.1
def cert (p : Params) (v : ℝ) (z : Plane) := p.lvFactor v z + p.δ * adjust p v z
def residual (p : Params) (v : ℝ) (z : Plane) :=
  U v (q z) * (1+3*v*q z - s v*A v (q z)) +
    (p.B + s v * (1+p.B))*z.1^2 -
    p.b^2 * A v (q z) * lin p v (q z) + C v * p.b * p.δ

variable {p : Params} {v σ : ℝ} {z : Plane}

lemma hor (h : locus p v) (z : Plane) :
    (p.field.eval z).1 = A v (q z) * (U v (q z) + p.b*z.1) + p.B*z.1^2 := by
  rw [field,Y_eval]
  simp only [h.1,h.2.2,A,U]
  ring

lemma C_pos (hf : flat p v) : 0 < C v := by
  unfold C
  linarith [(abs_le.mp hf.1).1]

lemma D_pos (hf : flat p v) : 0 < D p :=
  inv_pos.mpr (by linarith [(abs_le.mp hf.2.1).1])

lemma D_mul (hf : flat p v) : (1+2*p.B)*D p = 1 :=
  mul_inv_cancel₀ (by linarith [(abs_le.mp hf.2.1).1])

set_option maxHeartbeats 1800000 in
theorem derivative (h : locus p v) (hf : flat p v) {γ : ℝ → Plane} {t : ℝ}
    (hd : HasDerivAt γ ((σ • p.field).eval (γ t)) t) :
    HasDerivAt (cert p v ∘ γ)
      (((σ • p.field).div (γ t)) * cert p v (γ t) + σ*p.δ*residual p v (γ t)) t := by
  have hx := deriv_x hd
  have hq : HasDerivAt (fun u => q (γ u)) ((σ • p.field).eval (γ t)).2 t :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd).const_add 1
  rw [QuadField.eval_smul,field,Y_eval] at hx hq
  simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at hx hq
  have hr := (hq.const_mul v).const_add 1
  have hh := hq.mul (((hr.pow 2).add ((hx.const_mul p.b).mul hr)).add
    ((hx.pow 2).const_mul p.B))
  have ha := ((((hq.const_mul (C v)).add_const (D p)).const_mul p.b).sub
    (hx.const_mul (s v))).const_mul p.δ
  refine (hh.add ha).congr_deriv ?_
  rw [div_eval,h.1,h.2.2]
  simp only [cert,adjust,lvFactor,residual,lin,U,A,C,Pi.add_apply,Pi.pow_apply,Pi.mul_apply]
  linear_combination (-σ*(q (γ t))^2*(γ t).1*(p.b*(γ t).1+2*q (γ t)*v+2) -
    2*σ*p.δ*p.b*q (γ t)*(γ t).1) * h.2.1 -
    σ*p.δ*p.b*(γ t).1 * D_mul hf

end CrossZero.Params.LV
