module

public import CrossZero.OrdinaryWeight

@[expose] public section

/-! Strict weighted-mean inequality for S₁. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.UpperArc
open Horizontal
variable {e t : ℝ} {p : Settings}

lemma Safe.density_on (h : Safe p e) : ContinuousOn (density p) (Icc 0 e) :=
  fun _ ht => ((h.below ht.2).density_c.continuousAt.comp
    (f := fun s => (p,s)) (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt

lemma Safe.moment_on (h : Safe p e) : ContinuousOn (moment p) (Icc 0 e) :=
  fun _ ht => ((h.below ht.2).moment_c.continuousAt.comp
    (f := fun s => (p,s)) (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt

lemma ratioAt_eq (p : Settings) (ht : 0 < t) : ratioAt (p,t) = S₁ p.a p.k t := ite_eq_left ht

lemma Safe.mass_pos (h : Safe p e) (he : 0 < e) : 0 < mass p e := by
  refine intervalIntegral.integral_pos he h.density_on ?_ ⟨e,right_mem_Icc.mpr he.le,h.density_pos he⟩
  exact fun t ht => ((h.below ht.2).density_pos ht.1).le

lemma Safe.firstMoment_pos (h : Safe p e) (he : 0 < e) : 0 < firstMoment p e := by
  refine intervalIntegral.integral_pos he h.moment_on ?_ ⟨e,right_mem_Icc.mpr he.le,?_⟩
  · exact fun t ht => mul_nonneg ((h.below ht.2).density_pos ht.1).le (sNorm_nonneg _ _ _)
  · rw [moment,ratioAt_eq p he]
    exact mul_pos (h.density_pos he) (S₁_pos _ _ he)

theorem Safe.firstMoment_lt (h : Safe p e) (he : 0 < e) :
    firstMoment p e < mass p e*S₁ p.a p.k e := by
  rw [← sub_pos,firstMoment,mass,← intervalIntegral.integral_mul_const,
    ← intervalIntegral.integral_sub (f := fun t => density p t * S₁ p.a p.k e)
      ((h.density_on.mul continuousOn_const).intervalIntegrable_of_Icc
      he.le) (h.moment_on.intervalIntegrable_of_Icc he.le)]
  apply intervalIntegral.integral_pos (f := fun t => density p t*S₁ p.a p.k e-moment p t)
    he ((h.density_on.mul continuousOn_const).sub h.moment_on)
  · intro t ht
    rw [moment,ratioAt_eq _ ht.1,← mul_sub]
    exact mul_nonneg ((h.below ht.2).density_pos ht.1).le
      (sub_nonneg.mpr ((S₁_strict _ _).monotoneOn ht.1 he ht.2))
  · have ht := half_pos he
    have hu := half_lt_self he
    refine ⟨e/2,⟨ht.le,hu.le⟩,?_⟩
    rw [moment,ratioAt_eq _ ht,← mul_sub]
    exact mul_pos ((h.below hu.le).density_pos ht)
      (sub_pos.mpr ((S₁_strict _ _) ht he hu))

end CrossZero.UpperArc
