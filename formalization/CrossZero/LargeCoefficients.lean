module

public import CrossZero.LargeAxes

@[expose] public section

/-! The angular contribution is strictly decreasing in the
coefficient b at the symmetric base. The numerator as a function
of b vanishes identically there. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.UpperArc.Far
open Horizontal
variable {N : ℕ} {v c a k T M β : ℝ}
  {b : Chart (outer M) (2+1)} {w : Weight b (N+1)}

def Dcomp (f : Side w c v a k T) (g : Side w c v (-a) k T) := farCompare f g ∘ unpack
def Ncomp (f : Side w c v a k T) (g : Side w c v (-a) k T) := numerator f g ∘ unpack

lemma smooth_D (hb : |β| < 2) (f : Side w c v a k T) (g : Side w c v (-a) k T) :
    ContDiffAt ℝ 2 (Dcomp f g) (ref a k β T) := by
  have hc : ContDiffAt ℝ 2 (farCompare f g) (0,preset a k β,T) :=
    ((preset_far a k hb).smooth f g).of_le (by norm_num)
  rw [← unpack_ref] at hc
  exact hc.comp _ (f := unpack) unpack_c.contDiffAt

lemma smooth_N (β : ℝ) (f : Side w c v a k T) (g : Side w c v (-a) k T) :
    ContDiffAt ℝ 2 (Ncomp f g) (ref a k β T) :=
  (numerator_c (p := preset a k β) rfl f g).comp _ (f := unpack) unpack_c.contDiffAt

lemma zero_D (hb : |β| < 2) (f : Side w c v 0 k T) (g : Side w c v (-(0:ℝ)) k T) :
    Dcomp f g (ref 0 k β T) = angular (-β) := by
  have he := (preset_far 0 k hb).value f g
  change _ = angular (-β) - (Real.log (foot (-0) k T)-Real.log (foot 0 k T)) at he
  simp only [neg_zero,sub_self,_root_.sub_zero] at he
  exact he

lemma ref_N (a k β : ℝ) (f : Side w c v a k T) (g : Side w c v (-a) k T) :
    Ncomp f g (ref a k β T) = factorN a k T * (-a*slopeS a k T) := by
  exact (numerator0 (p := preset a k β) rfl f g).trans
    (Regular.leadingN_zero (p := preset a k β) f.entrance.reg rfl rfl)

lemma zero_N (β : ℝ) (f : Side w c v 0 k T) (g : Side w c v (-(0:ℝ)) k T) :
    Ncomp f g (ref 0 k β T) = 0 := by simp [ref_N]

lemma unit_angle (_hb : |β| < 2) :
    angular (-β) = β*(-Real.pi/Real.sqrt (4-β^2)) := by
  simp only [angular,neg_sq]
  ring

lemma bPart_D (hb : |β| < 2) (f : Side w c v 0 k T) (g : Side w c v (-(0:ℝ)) k T) :
    bPart (Dcomp f g) (ref 0 k β T) = -Real.pi/Real.sqrt (4-β^2) := by
  by_cases h : β = 0
  · subst β
    have hh : HasDerivAt (fun t => Dcomp f g (ref 0 k t T)) (Real.pi/2 * (-1)) 0 := by
      have h₁ : HasDerivAt angular (Real.pi/2) (-(0:ℝ)) := by rw [neg_zero];exact angular_derivative
      apply (h₁.comp 0 (hasDerivAt_id' 0).neg).congr_of_eventuallyEq
      filter_upwards [continuousAt_id.abs.eventually (gt_mem_nhds hb)] with t ht
      exact zero_D ht f g
    change Fiber.divide (fun y => Dcomp f g (y,0)) (ref 0 k 0 T).1 = _
    rw [Fiber.divide,ite_eq_left (show (ref 0 k 0 T).1.2 = 0 from rfl)]
    change deriv (fun t => Dcomp f g (ref 0 k t T)) 0 = _
    rw [hh.deriv]
    norm_num
    ring
  apply mul_left_cancel₀ h
  rw [bPart_eq,zero_D hb,zero_D (by norm_num),unit_angle hb]
  simp [angular]

lemma bPart_N (β : ℝ) (f : Side w c v 0 k T) (g : Side w c v (-(0:ℝ)) k T) :
    bPart (Ncomp f g) (ref 0 k β T) = 0 := by
  apply Fiber.divide_zero (f := fun y => Ncomp f g (y,0))
    (p := (ref 0 k β T).1.1) (t := β)
  · exact Eventually.of_forall fun t => zero_N t f g
  exact zero_N β f g

lemma bPart_neg (hb : |β| < 2) (f : Side w c v 0 k T) (g : Side w c v (-(0:ℝ)) k T) :
    bPart (Dcomp f g) (ref 0 k β T) < 0 := by
  rw [bPart_D hb]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos Real.pi_pos)
    (Real.sqrt_pos_of_pos (Horizontal.gap_pos hb))

end CrossZero.UpperArc.Far
