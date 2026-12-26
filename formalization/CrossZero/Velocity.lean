module

public import CrossZero.RateTransport

@[expose] public section

/-! First derivatives along specified vectors. Every such statement
includes ordinary differentiability at the base point. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Fiber

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

structure Jet (f : E → F) (x v : E) (w : F) : Prop where
  diff : DifferentiableAt ℝ f x
  eq : fderiv ℝ f x v = w

namespace Jet
variable {f g : E → F} {x v : E} {y z : F} {u : G}
  {a b : ℝ} {r s : E → ℝ}

lemma of_has {A : E →L[ℝ] F} (h : HasFDerivAt f A x) (v) :
    Jet f x v (A v) := ⟨h.differentiableAt,by rw [h.fderiv]⟩

lemma const (x v : E) (z : F) : Jet (fun _ => z) x v 0 :=
  of_has (hasFDerivAt_const _ _) v

lemma identity (x v : E) : Jet (fun x => x) x v v := of_has (hasFDerivAt_id _) _

lemma change (h : Jet f x v y) (h' : y = z) : Jet f x v z := h' ▸ h

lemma comp {k : F → G} (hg : Jet k (f x) y u) (hf : Jet f x v y) :
    Jet (fun t => k (f t)) x v u := by
  refine (of_has (hg.diff.hasFDerivAt.comp x hf.diff.hasFDerivAt) v).change ?_
  rw [ContinuousLinearMap.comp_apply,hf.eq,hg.eq]

lemma prod {k : E → G} (hf : Jet f x v y) (hg : Jet k x v u) :
    Jet (fun t => (f t,k t)) x v (y,u) := by
  refine (of_has (hf.diff.hasFDerivAt.prodMk hg.diff.hasFDerivAt) v).change ?_
  exact Prod.ext hf.eq hg.eq

lemma fst {k : E → F × G} {w : F × G} (h : Jet k x v w) :
    Jet (fun t => (k t).1) x v w.1 := by
  refine (of_has h.diff.hasFDerivAt.fst v).change ?_
  exact congrArg Prod.fst h.eq

lemma snd {k : E → F × G} {w : F × G} (h : Jet k x v w) :
    Jet (fun t => (k t).2) x v w.2 := by
  refine (of_has h.diff.hasFDerivAt.snd v).change ?_
  exact congrArg Prod.snd h.eq

lemma add (hf : Jet f x v y) (hg : Jet g x v z) :
    Jet (fun t => f t+g t) x v (y+z) := by
  refine (of_has (hf.diff.hasFDerivAt.add hg.diff.hasFDerivAt) v).change ?_
  rw [add_apply,hf.eq,hg.eq]

lemma neg (hf : Jet f x v y) : Jet (fun t => -f t) x v (-y) := by
  refine (of_has hf.diff.hasFDerivAt.neg v).change ?_
  rw [neg_apply,hf.eq]

lemma sub (hf : Jet f x v y) (hg : Jet g x v z) :
    Jet (fun t => f t-g t) x v (y-z) := by
  refine (of_has (hf.diff.hasFDerivAt.sub hg.diff.hasFDerivAt) v).change ?_
  rw [sub_apply,hf.eq,hg.eq]

lemma smul (hr : Jet r x v a) (hf : Jet f x v y) :
    Jet (fun t => r t • f t) x v (r x • y + a • f x) := by
  refine (of_has (hr.diff.hasFDerivAt.smul hf.diff.hasFDerivAt) v).change ?_
  rw [add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,hf.eq,hr.eq]

lemma mul (hr : Jet r x v a) (hs : Jet s x v b) :
    Jet (fun t => r t*s t) x v (r x*b+a*s x) := hr.smul hs

lemma scalar (hr : Jet r x v a) (c : ℝ) : Jet (fun t => c*r t) x v (c*a) :=
  ((const x v c).mul hr).change (by simp)

lemma line (hf : Jet f x v y) :
    HasDerivAt (fun t : ℝ => f (x+t • v)) y 0 := by
  have h0 : HasDerivAt (fun t : ℝ => x+t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  rw [← hf.eq]
  exact hf.diff.hasFDerivAt.comp_hasDerivAt_of_eq 0 h0 (by simp)

lemma of_line (hf : DifferentiableAt ℝ f x)
    (h : HasDerivAt (fun t : ℝ => f (x+t • v)) y 0) : Jet f x v y :=
  ⟨hf,(line (of_has hf.hasFDerivAt v)).unique h⟩

lemma exp (hr : Jet r x v a) :
    Jet (fun t => Real.exp (r t)) x v (Real.exp (r x)*a) := by
  refine of_line hr.diff.exp ?_
  simpa using hr.line.exp

lemma pow (hr : Jet r x v a) (n : ℕ) :
    Jet (fun t => r t ^ n) x v ((n:ℝ)*r x^(n-1)*a) := by
  refine of_line (hr.diff.pow n) ?_
  simpa [Pi.pow_def] using hr.line.pow n

lemma div (hr : Jet r x v a) (hs : Jet s x v b) (hne : s x ≠ 0) :
    Jet (fun t => r t/s t) x v ((a*s x-r x*b)/s x^2) := by
  refine of_line (by simpa [div_eq_mul_inv,Pi.mul_def,Pi.inv_def] using hr.diff.mul (hs.diff.inv hne)) ?_
  simpa [Pi.div_def] using hr.line.div hs.line (by simpa using hne)

lemma along {γ : ℝ → E} {t : ℝ} (hf : Jet f (γ t) v y) (hγ : HasDerivAt γ v t) :
    HasDerivAt (fun s => f (γ s)) y t := by
  rw [← hf.eq]
  exact hf.diff.hasFDerivAt.comp_hasDerivAt t hγ

end Jet
end CrossZero.Fiber
