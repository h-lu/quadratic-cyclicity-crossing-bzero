module

public import CrossZero.OrdinaryLeading

@[expose] public section

/-! The same bracket in the smooth numerator, including when
the limiting bottom polynomials vanish. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.UpperArc
open Horizontal
variable {a k T : ℝ} {p : Settings}

def factorN (a k T : ℝ) :=
  (foot (-a) k T + foot a k T)*(k+foot (-a) k T*foot a k T)/base k T
def slopeS (a k T : ℝ) := S₁ a k (E k T)

lemma Regular.factorN_pos (h : Regular k T) (a : ℝ) : 0 < factorN a k T :=
  div_pos (mul_pos (add_pos (h.foot_pos _) (h.foot_pos _)) (product_pos a k h.E_pos)) h.2

lemma Regular.slopeS_pos (h : Regular k T) (a : ℝ) : 0 < slopeS a k T := S₁_pos _ _ h.E_pos

lemma Regular.factorN_c (h : Regular k T) (a : ℝ) :
    ContinuousAt (fun x : Plane × ℝ => factorN x.1.1 x.1.2 x.2) ((a,k),T) := by
  have hr := (h.foot_c (-a) 0).continuousAt.comp (x := ((a,k),T))
    (f := fun x : Plane × ℝ => ((-x.1.1,x.1.2),x.2)) (by fun_prop)
  have hl := (h.foot_c a 0).continuousAt
  exact ((hr.add hl).mul (continuousAt_fst.snd.add (hr.mul hl))).div
    (show ContinuousAt (fun x : Plane × ℝ => base x.1.2 x.2) ((a,k),T) by
      unfold base;fun_prop) h.2.ne'

lemma Regular.slopeS_c (h : Regular k T) (a : ℝ) :
    ContinuousAt (fun x : Plane × ℝ => slopeS x.1.1 x.1.2 x.2) ((a,k),T) := by
  have hi := (h.E_c 0).continuousAt.comp (x := ((a,k),T))
    (f := fun x : Plane × ℝ => (x.1.2,x.2)) (continuousAt_fst.snd.prodMk continuousAt_snd)
  exact (S₁_smooth a k h.E_pos 0).continuousAt.comp (f := fun x : Plane × ℝ => (x.1,E x.1.2 x.2))
    (continuousAt_fst.prodMk hi)

lemma Regular.slopeS_eq (h : Regular k T) (a : ℝ) :
    a*slopeS a k T*(k+foot (-a) k T*foot a k T) = a-foot (-a) k T+foot a k T :=
  (eq_div_iff (product_pos a k h.E_pos).ne').mp (S₁_mul a k (E k T))

lemma numerator_identity {r l b g s : ℝ} (h : a*s*(k+r*l) = a-r+l) :
    cubic (-a) k r*(l^2-b*l+g) - cubic a k l*(r^2-(-b)*r+g) =
      (r+l)*(k+r*l)*(-(b+a)-a*(g-k)*s) := by
  unfold cubic
  linear_combination (r+l)*(g-k)*h

lemma Regular.leadingN_one (h : Regular p.k T) (hm : p.m = 1) :
    leadingN p T = factorN p.a p.k T*(-A₀ p-C₀ p*slopeS p.a p.k T) := by
  simp only [leadingN,leading,Settings.flip_m,Settings.flip_b,Settings.flip_g,hm,one_mul,
    factorN,div_mul_eq_mul_div]
  exact congrArg (· / base p.k T) (numerator_identity (b := p.b) (g := p.g) (h.slopeS_eq p.a))

lemma Regular.leadingN_zero (h : Regular p.k T) (hm : p.m = 0) (hg : p.g = 1) :
    leadingN p T = factorN p.a p.k T*(-p.a*slopeS p.a p.k T) := by
  simp only [leadingN,leading,Settings.flip_m,Settings.flip_b,Settings.flip_g,hm,hg,zero_mul,
    zero_pow (by decide : 2 ≠ 0),mul_zero,sub_self,zero_add,mul_one,factorN,div_mul_eq_mul_div]
  apply congrArg (· / base p.k T)
  unfold cubic
  linear_combination (foot (-p.a) p.k T+foot p.a p.k T)*h.slopeS_eq p.a

lemma ordinaryValue_eq (p : Settings) (T : ℝ) :
    ordinaryValue (p,foot p.a p.k T) = potential p (E p.k T) := by
  rw [ordinaryValue,foot,one_div_one_div]
  rfl

end CrossZero.UpperArc
