module

public import CrossZero.RadiusTaylor

@[expose] public section

attribute [local instance 2000] CrossZero.QuadField.toEuclid._proof_2 CrossZero.q₀._proof_1

/-! First derivatives of Ψ.  We spell out the Euclidean scalar product
since the ambient product type is used only for its topology. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Radius

def dot (x y : Z) := x.p*y.p + x.l*y.l + x.v*y.v + x.r*y.r + x.t*y.t

def grad (β : ℝ) (z : Z) : Z :=
  (z.v*z.t^2 + 4*β*(z.t+β)*z.v,
   -z.v*z.r*z.t - 2*β*(z.t+β)*z.l,
   z.p*z.t^2 - z.l*z.r*z.t + 2*z.v*z.r^2 + 4*β*(z.t+β)*z.p,
   z.v*(-z.l*z.t+2*z.v*z.r),
   z.v*(2*z.p*z.t-z.l*z.r) - β*(z.l^2-4*z.p*z.v))

def partialBeta (β : ℝ) (z : Z) := -(z.t+2*β)*(z.l^2-4*z.p*z.v)

lemma psi_smooth {j : ℕ∞ω} : ContDiff ℝ j (fun x : ℝ × Z => psi x.1 x.2) := by
  unfold psi Z.p Z.l Z.v Z.r Z.t
  fun_prop

lemma grad_smooth {j : ℕ∞ω} : ContDiff ℝ j (fun x : ℝ × Z => grad x.1 x.2) := by
  unfold grad Z.p Z.l Z.v Z.r Z.t
  fun_prop

lemma partial_smooth {j : ℕ∞ω} : ContDiff ℝ j (fun x : ℝ × Z => partialBeta x.1 x.2) := by
  unfold partialBeta Z.p Z.l Z.v Z.t
  fun_prop

@[simp] lemma psi_zero : psi 0 z₀ = 0 := by norm_num [psi,z₀,Z.p,Z.l,Z.v,Z.r,Z.t]
@[simp] lemma grad_zero : grad 0 z₀ = (0,0,1,0,0) := by
  norm_num [grad,z₀,Z.p,Z.l,Z.v,Z.r,Z.t]
@[simp] lemma partial_zero : partialBeta 0 z₀ = -1 := by
  norm_num [partialBeta,z₀,Z.p,Z.l,Z.v,Z.r,Z.t]

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E × F} {v : E × F} {a : ℝ}

lemma firstD (h : HasDerivAt f v a) : HasDerivAt (fun t => (f t).1) v.1 a :=
  (ContinuousLinearMap.fst ℝ E F).hasFDerivAt.comp_hasDerivAt a h

lemma secondD (h : HasDerivAt f v a) : HasDerivAt (fun t => (f t).2) v.2 a :=
  (ContinuousLinearMap.snd ℝ E F).hasFDerivAt.comp_hasDerivAt a h

end

lemma psi_deriv {b : ℝ → ℝ} {z : ℝ → Z} {a db : ℝ} {dz : Z}
    (hb : HasDerivAt b db a) (hz : HasDerivAt z dz a) :
    HasDerivAt (fun t => psi (b t) (z t))
      (partialBeta (b a) (z a)*db + dot (grad (b a) (z a)) dz) a := by
  have hp := firstD hz
  have hl := firstD (secondD hz)
  have hv := firstD (secondD (secondD hz))
  have hr := firstD (secondD (secondD (secondD hz)))
  have ht := secondD (secondD (secondD (secondD hz)))
  have h₁ := hv.mul (((hp.mul (ht.pow 2)).sub ((hl.mul hr).mul ht)).add (hv.mul (hr.pow 2)))
  have h₂ := (hb.mul (ht.add hb)).mul ((hl.pow 2).sub (((hp.const_mul 4).mul hv)))
  refine (h₁.sub h₂).congr_deriv ?_
  simp [partialBeta,dot,grad,Z.p,Z.l,Z.v,Z.r,Z.t]
  ring

def square (z : Z) := dot (z-z₀) (z-z₀)

lemma square_deriv {z : ℝ → Z} {a : ℝ} {dz : Z} (hz : HasDerivAt z dz a) :
    HasDerivAt (fun t => square (z t)) (2*dot (z a-z₀) dz) a := by
  have h := hz.sub_const z₀
  have hp := firstD h
  have hl := firstD (secondD h)
  have hv := firstD (secondD (secondD h))
  have hr := firstD (secondD (secondD (secondD h)))
  have ht := secondD (secondD (secondD (secondD h)))
  refine (((((hp.mul hp).add (hl.mul hl)).add (hv.mul hv)).add (hr.mul hr)).add
    (ht.mul ht)).congr_deriv ?_
  unfold dot Z.p Z.l Z.v Z.r Z.t
  ring

lemma dot_smul (c : ℝ) (x y : Z) : dot (c • x) y = c*dot x y := by
  simp [dot,Z.p,Z.l,Z.v,Z.r,Z.t]
  ring

end CrossZero.Radius
