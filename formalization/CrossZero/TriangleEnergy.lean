module

public import CrossZero.TriangleBox

@[expose] public section

/-! A continuous defining equation up to q=0, including the limit
when the energy of the upper saddle vanishes. -/
noncomputable section
open Set Filter Topology Real MeasureTheory
namespace CrossZero.Power.Upper.Triangle

def residue (U : ℝ) (x : ℝ × ℝ) (z : Plane) :=
  (q z)^x.1 * (z.1^2/2 + poly (model U x.1) (q z)) - x.2^x.1 * poly (model U x.1) x.2

variable {U : ℝ} {z : Plane} {x : ℝ × ℝ}
variable {S : Data} {M Q r t L R K D : ℝ}

lemma joint_cont (hx : 0 < x.1) (U : ℝ) (z : Plane) :
    ContinuousAt (fun v : (ℝ × ℝ) × Plane => residue U v.1 v.2) (x,z) := by
  have hc : ContinuousAt (fun v : (ℝ × ℝ) × Plane => (q v.2)^v.1.1) (x,z) :=
    (continuous_q.comp continuous_snd).continuousAt.rpow continuousAt_fst.fst (Or.inr hx)
  have ht : ContinuousAt (fun v : (ℝ × ℝ) × Plane => v.1.2^v.1.1) (x,z) :=
    continuousAt_fst.snd.rpow continuousAt_fst.fst (Or.inr hx)
  have hh : 0 < 1+x.1 := by positivity
  have hj : 0 < 2+x.1 := by positivity
  unfold residue poly model
  simp only
  fun_prop (disch := first | exact hx.ne' | exact hh.ne' | exact hj.ne')

lemma vertical_cont (hx : 0 < x.1) (U : ℝ) : Continuous (residue U x) := by
  rw [continuous_iff_continuousAt]
  intro z
  exact (joint_cont hx U z).comp (f := fun z => (x,z)) (x := z) (by fun_prop)

lemma horizontal_cont (hx : 0 < x.1) (U : ℝ) (z : Plane) :
    ContinuousAt (fun y => residue U y z) x :=
  (joint_cont hx U z).comp (f := fun y => (y,z)) (x := x) (by fun_prop)

lemma critical_poly (hu : 2 < U) (r : ℝ) :
    poly (model U (exponent U)) r = -(slopeLine U r)^2 / 2 := by
  have hp : 0 < U := by linarith
  have hh : 0 < U-2 := by linarith
  have ht : 0 < U-1 := by linarith
  rw [slopeLine,mul_pow,sq_sqrt hh.le]
  change -1/exponent U + r/(1+exponent U) - Melnikov.c U*r^2/(2+exponent U) = _
  have h₁ : 1+exponent U = U/(U-2) := by unfold exponent; field_simp; ring
  have h₂ : 2+exponent U = 2*(U-1)/(U-2) := by unfold exponent; field_simp; ring
  rw [h₁,h₂,Melnikov.c,exponent]
  field_simp
  ring

lemma critical_residue (hu : 2 < U) (z : Plane) :
    residue U (exponent U,U) z =
      (q z)^(exponent U) * (z.1^2 - slopeLine U (q z)^2)/2 := by
  have hp : 0 < U := by linarith
  simp only [residue,critical_poly hu,show slopeLine U U = 0 by simp [slopeLine,hp.ne']]
  ring

lemma critical_negative (hu : 2 < U) (hp : 0 < q z) (hh : |z.1| < slopeLine U (q z)) :
    residue U (exponent U,U) z < 0 := by
  rw [critical_residue hu]
  have he := (sq_lt_sq₀ (abs_nonneg z.1) ((abs_nonneg _).trans hh.le)).mpr hh
  rw [sq_abs] at he
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg
    (Real.rpow_pos_of_pos hp _) (sub_neg.mpr he)) (by norm_num)

lemma critical_zero (hu : 2 < U) (hz : z ∈ box U)
    (he : residue U (exponent U,U) z = 0) : z ∈ outline U := by
  obtain ⟨_,hq,hq'⟩ := box_iff.mp hz
  refine ⟨hz,?_⟩
  rcases hq.eq_or_lt with ha|ha
  · exact Or.inl ha.symm
  have hp : 0 < U := by linarith
  have hs : 0 ≤ slopeLine U (q z) :=
    mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr ((div_le_one hp).mpr hq'))
  rw [critical_residue hu,div_eq_zero_iff] at he
  have hh := (mul_eq_zero.mp (he.resolve_right (by norm_num))).resolve_left
    (Real.rpow_pos_of_pos ha _).ne'
  exact Or.inr ((sq_eq_sq₀ (abs_nonneg z.1) hs).mp (by rw [sq_abs]; exact sub_eq_zero.mp hh))

lemma residue_eq (h : Window S M) (Q : ℝ) (z : Plane) :
    residue S.U (S.d,Q) z = E S z - V S Q := by
  simp only [residue,E,V,ite_eq_right h.pos.ne',W,poly,model,h.saddle.2.2.1]
  ring

end CrossZero.Power.Upper.Triangle
