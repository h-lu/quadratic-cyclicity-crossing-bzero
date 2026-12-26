module

public import CrossZero.FamilyLift

@[expose] public section

/-! Calculus of the three terms in the time variable. -/
noncomputable section
open Set Filter Topology Real
open scoped ContDiff
namespace CrossZero.UpperArc.Peak.Three
open Saddle

def power (J p t : ℝ) := t^(J*p)
def form (J p q s d L R : ℝ) (A C : ℝ → ℝ) (t : ℝ) :=
  (power J p t*L*(1+s*A t)-power J q t*R+d*s*R*L*C t)/power J q t

def upper (J k s : ℝ) (A : ℝ → ℝ) (t : ℝ) :=
  k*(1+s*A t)+t/J*deriv A t
def lower (J q : ℝ) (C : ℝ → ℝ) (t : ℝ) :=
  q*C t-t/J*deriv C t

variable {J p q s d L R t : ℝ} {A C : ℝ → ℝ}

lemma power_pos (J p : ℝ) (ht : 0 < t) : 0 < power J p t := rpow_pos_of_pos ht _

lemma power_deriv (J p : ℝ) (ht : 0 < t) :
    HasDerivAt (power J p) (J*p*power J p t/t) t := by
  apply (hasDerivAt_rpow_const (p := J*p) (Or.inl ht.ne')).congr_deriv
  rw [rpow_sub_one ht.ne',power]
  ring

theorem form_deriv (hJ : 0 < J) (hs : 0 < s) (ht : 0 < t)
    (ha : HasDerivAt A (deriv A t) t) (hc : HasDerivAt C (deriv C t) t) (p q d L R : ℝ) :
    HasDerivAt (form J p q s d L R A C)
    (s*L*J/(t*power J q t)*(power J p t*upper J ((p-q)/s) s A t - d*R*lower J q C t)) t := by
  have hy := power_pos J q ht
  have h₁ := ((power_deriv J p ht).mul_const L).mul ((ha.const_mul s).const_add 1)
  have h₂ := (power_deriv J q ht).mul_const R
  have h₃ := hc.const_mul (d*s*R*L)
  apply (((h₁.sub h₂).add h₃).div (power_deriv J q ht) hy.ne').congr_deriv
  simp only [Pi.mul_apply,Pi.sub_apply,Pi.add_apply,upper,lower]
  field_simp
  ring

def test (J p : ℝ) (B : ℝ → ℝ) (t : ℝ) := power J p t*B t

theorem test_deriv {B : ℝ → ℝ} (ht : 0 < t)
    (hb : HasDerivAt B (deriv B t) t) (J p : ℝ) :
    HasDerivAt (test J p B) (power J p t/t*(J*p*B t+t*deriv B t)) t := by
  apply ((power_deriv J p ht).mul hb).congr_deriv
  field_simp

end CrossZero.UpperArc.Peak.Three
