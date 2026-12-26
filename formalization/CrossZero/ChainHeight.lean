module

public import CrossZero.Geometry

@[expose] public section

/-! Uniform spherical estimates for the two finite arcs (2.2). -/
noncomputable section
open Filter Set Topology Metric
namespace CrossZero

def chainY (d x : ℝ) := (1+2*d) * (1-d*x^2) / (2*d) - 1

variable {d x R X Y : ℝ}

lemma chainY_eq (hd : 0 < d) (x : ℝ) :
    chainY d x = 1/(2*d) - (1+2*d)/2 * x^2 := by
  unfold chainY
  field_simp
  ring

lemma chain_dom (hd : 0 < d) :
    x ∈ Icc (-(Real.sqrt d)⁻¹) (Real.sqrt d)⁻¹ ↔ -1 ≤ chainY d x := by
  rw [mem_Icc,← abs_le,← sq_le_sq₀ (abs_nonneg x) (by positivity),sq_abs,inv_pow,
    Real.sq_sqrt hd.le,← one_div,le_div_iff₀ hd,chainY]
  rw [le_sub_iff_add_le,neg_add_cancel,le_div_iff₀ (by positivity),zero_mul]
  rw [mul_comm (x^2),mul_nonneg_iff_of_pos_left (by positivity : 0 < 1+2*d),sub_nonneg]

lemma chain_tall (hR : 2 ≤ R) (hd : 0 < d) (hs : d ≤ 1/(8*R^2)) (hx : |x| ≤ R) :
    R < chainY d x := by
  have hr : 0 < R := by linarith
  have h₁ := (le_div_iff₀ (by positivity)).mp hs
  have hd' : d ≤ 1/2 := by
    have : 2 ≤ 8*R^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this hd.le]
  have h₂ : 4*R^2 ≤ 1/(2*d) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have h₃ := (sq_le_sq.mpr (hx.trans (le_abs_self R)))
  rw [chainY_eq hd]
  nlinarith [mul_le_mul_of_nonneg_right hd' (sq_nonneg x)]

theorem chain_ray (hR : 2 ≤ R) (hd : 0 < d) (hs : d ≤ 1/(8*R^2))
    (hu : X^2+Y^2 = 1) (hy : 0 ≤ Y) :
    ∃ t ≥ R, poincareEmbed (t*X,t*Y) ∈ chain d := by
  have hX : |X| ≤ 1 := by rw [← sq_le_sq₀ (abs_nonneg _) zero_le_one,sq_abs]; nlinarith
  have hY : Y ≤ 1 := by nlinarith [sq_nonneg X]
  have ht : R < 1/(2*d) := by
    simpa [chainY_eq hd] using chain_tall hR hd hs (x := 0) (by rw [abs_zero]; linarith)
  let T := 1/(2*d)
  have hT : 2 ≤ T := hR.trans ht.le
  let f := fun t => chainY d (t*X)-t*Y
  have hc : Continuous f := by unfold f chainY; fun_prop
  have h₀ : 0 ≤ f 0 := by
    simp [f,chainY_eq hd]
    positivity
  have h₁ : f T ≤ 0 := by
    have h₁ : 1 ≤ (1+2*d)/2 * T := by nlinarith
    have h₂ : 1-Y ≤ X^2 := by nlinarith
    have h₃ : T*(1-Y) ≤ T*((1+2*d)/2*T*X^2) := by
      have hT' : 0 ≤ T := by linarith
      exact mul_le_mul_of_nonneg_left (h₂.trans (le_mul_of_one_le_left (sq_nonneg _) h₁)) hT'
    unfold f
    rw [chainY_eq hd]
    change T - _ - _ ≤ 0
    linarith
  obtain ⟨t,ht',he⟩ := intermediate_value_Icc' (show 0 ≤ T by linarith) hc.continuousOn
    (show (0:ℝ) ∈ Icc (f T) (f 0) from ⟨h₁,h₀⟩)
  have heq : chainY d (t*X) = t*Y := sub_eq_zero.mp he
  have hl : R ≤ t := by
    by_contra! h
    have htx : |t*X| ≤ R := by
      rw [abs_mul,abs_of_nonneg ht'.1]
      exact (mul_le_of_le_one_right ht'.1 hX).trans h.le
    exact (chain_tall hR hd hs htx).not_ge
      (heq.trans_le ((mul_le_of_le_one_right ht'.1 hY).trans h.le))
  have hm : -1 ≤ chainY d (t*X) := heq.symm ▸ (by linarith [mul_nonneg ht'.1 hy] : -1 ≤ t*Y)
  exact ⟨t,hl,Or.inr ⟨t*X,(chain_dom hd).mpr hm,congrArg (fun y => poincareEmbed (t*X,y)) heq⟩⟩

end CrossZero
