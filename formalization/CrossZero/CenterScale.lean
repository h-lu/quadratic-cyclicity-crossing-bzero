module

public import CrossZero.CenterCoordinates

@[expose] public section

/-! The prescribed level sets in physical coordinates. The
centred scaled variables have no singularity at m=0. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Center
open Horizontal Defect
variable {n : ℕ} {a k T m c : ℝ} {p : Settings} {y : Triple}

def OK (c : ℝ) (y : Triple) := 0 < 1+4*coeff c y ∧ 0 < Mixed.gain (coeff c y)

lemma ok (c k T : ℝ) : ∀ᶠ y in 𝓝 (basePt k T), OK c y := by
  have hi := (coeff_c (r := 1) c).continuous.tendsto (basePt k T)
  rw [coeff0] at hi
  exact hi.eventually ((show ∀ᶠ t in 𝓝 (0:ℝ), 0 < 1+4*t from
    (show ContinuousAt (fun t : ℝ => 1+4*t) 0 by fun_prop).eventually
      (lt_mem_nhds (by norm_num))).and Mixed.gain_positive)

lemma star_eq (h : OK c y) : c^2*star c y = Bstar (coeff c y) := by
  apply mul_right_cancel₀ h.2.ne'
  rw [Mixed.star_mul h.1,star,mul_assoc,div_mul_cancel₀ _ h.2.ne',coeff,mul_pow,mul_assoc]

lemma defect (h : OK c y) (hc : 0 < c) (hy : 0 < y.1.1) (a G A d : ℝ) :
    ((raw c y a G A d).1.actual c).phaseDefect =
      c*|A| + c^3*y.1.1*|a*G| := by
  have he : c*(A-y.1.1*a*shape c y)+c*y.1.1*a*q₀ (coeff c y) = c*A := by
    unfold shape;ring
  have hg : c^2*(G+star c y)-Bstar (coeff c y) = c^2*G := by rw [← star_eq h];ring
  change |c*(A-y.1.1*a*shape c y)+c*y.1.1*a*q₀ (coeff c y)| +
    |c*y.1.1*a| * |c^2*(G+star c y)-Bstar (coeff c y)| = _
  rw [he,hg,abs_mul,abs_mul,abs_mul,abs_mul,abs_mul,abs_of_pos hc,abs_of_pos hy,
    abs_of_pos (pow_pos hc _)]
  ring

def normal (c : ℝ) (y : Triple) (a G A d : ℝ) : Settings :=
  ((1,a),(y.1.2,A-a*shape c y),(G+y.1.2/Mixed.gain (coeff c y),d))

def normalized (c : ℝ) (y : Triple) (a G A d : ℝ) : Zoom :=
  (y.1.1,normal c y a G A d,y.2)

lemma raw_eq (c : ℝ) (y : Triple) (a G A d : ℝ) :
    zoom (normalized c y a G A d) = raw c y a (y.1.1^2*G) (y.1.1*A) d := by
  simp only [normalized,normal,raw,zoom,star,Settings.stretch,Settings.m,Settings.b,Settings.a,
    Settings.k,Settings.g,Settings.δ,mul_one,mul_sub,mul_add,mul_div_assoc',mul_assoc]

lemma normal0 (c k T a G A d : ℝ) :
    normal c (basePt k T) a G A d = ((1,a),(k,A-a),(G+k,d)) := by
  norm_num [normal,Mixed.gain_zero,basePt,coeff,shape,q₀]

lemma normal_c (c k T a G A d : ℝ) (n : ℕ) :
    ContDiffAt ℝ n (fun x : Data => normalized c x.1.1.1.1 x.1.1.1.2 x.1.1.2 x.1.2 x.2)
      ((((basePt k T,a),G),A),d) := by
  have hs := (shape_c c k T n).comp ((((basePt k T,a),G),A),d) (f := fun x : Data => x.1.1.1.1)
    contDiffAt_fst.fst.fst.fst
  have hg : ContDiffAt ℝ n (fun x : Data => Mixed.gain (coeff c x.1.1.1.1))
      ((((basePt k T,a),G),A),d) := by
    have hi : ContDiffAt ℝ n Mixed.gain (coeff c (basePt k T)) := by
      rw [coeff0];exact Mixed.gain_smooth.of_le (by simp)
    exact hi.comp ((((basePt k T,a),G),A),d) (f := fun x : Data => coeff c x.1.1.1.1)
      ((coeff_c c).contDiffAt.comp _ contDiffAt_fst.fst.fst.fst)
  have hn : Mixed.gain (coeff c (basePt k T)) ≠ 0 := by rw [coeff0,Mixed.gain_zero];simp
  unfold normalized normal
  fun_prop (disch := exact hn)

end CrossZero.UpperArc.Center
