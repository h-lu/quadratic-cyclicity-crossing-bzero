module

public import CrossZero.DistanceSphere

@[expose] public section

/-! The equation of the upper arc in spherical coordinates. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Distance

variable {d : ℝ} {P : PoincareDisc}

lemma upper_arc (hd : 0 < d) (hp : P ∈ chain d) (hy : 0 < lat P) :
    0 < alt P ∧ alt P ^ 2 = 2*d*lat P*alt P + d*(1+2*d)*(P.val 0)^2 := by
  rcases hp with ⟨x,_,rfl⟩|⟨x,_,rfl⟩
  · simp only [lat,poincareEmbed,vec3_1] at hy
    exact False.elim ((div_nonpos_of_nonpos_of_nonneg (by norm_num : (-1:ℝ) ≤ 0)
      (Real.sqrt_nonneg _)).not_gt hy)
  refine ⟨poincareEmbed_val_2_pos _,?_⟩
  let y := chainY d x
  let R := Real.sqrt (1+x^2+y^2)
  have hR : 0 < R := by unfold R; positivity
  change (1/R)^2 = 2*d*(y/R)*(1/R) + d*(1+2*d)*(x/R)^2
  have he : 1 = 2*d*y + d*(1+2*d)*x^2 := by
    rw [show y = _ from chainY_eq hd x]
    field_simp; ring
  field_simp
  linarith

lemma upper_height (hd : 0 < d) (hp : P ∈ chain d) (hy : 0 < lat P) :
    2*d*lat P ≤ alt P := by
  obtain ⟨h₀,hq⟩ := upper_arc hd hp hy
  apply le_of_mul_le_mul_right _ h₀
  linarith [show 0 ≤ d*(1+2*d)*(P.val 0)^2 by positivity]

lemma height_formula (hd : 0 < d) (hp : P ∈ chain d) (hy : 0 < lat P) :
    alt P / Real.sqrt d = Real.sqrt d * lat P +
      Real.sqrt (d*lat P^2 + (1+2*d)*(1-lat P^2-alt P^2)) := by
  obtain ⟨_,h⟩ := upper_arc hd hp hy
  have hn : 1-lat P^2-alt P^2 = (P.val 0)^2 := by
    have hn := vec3_norm_sq P.val
    rw [P.norm_eq] at hn
    unfold lat alt
    linarith
  have hs := Real.sq_sqrt hd.le
  rw [hn,← sub_eq_iff_eq_add',eq_comm,Real.sqrt_eq_iff_eq_sq]
  · rw [← mul_div_cancel_right₀ (Real.sqrt d * lat P) (Real.sqrt_pos.mpr hd).ne',
      ← sub_div,div_pow,mul_right_comm (Real.sqrt d),← sq,hs]
    field_simp
    linarith
  · positivity
  · rw [sub_nonneg,le_div_iff₀ (Real.sqrt_pos.mpr hd)]
    rw [mul_right_comm,← sq,hs]
    linarith [upper_height hd hp hy,mul_pos hd hy]

end CrossZero.Distance
