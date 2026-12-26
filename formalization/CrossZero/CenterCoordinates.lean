module

public import CrossZero.DefectDivision
public import CrossZero.UpperOrdinary

@[expose] public section

/-! Coordinates for the two centres. In the notation of the paper
A is the negative of the first defect, scaled to the chart used
here. G is the signed quadratic defect. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Center
open Horizontal Defect
variable {n : ℕ} {a k T m c : ℝ} {p : Settings}

abbrev Axes := Three Triple
abbrev Data := Axes × ℝ
def seed (a k T : ℝ) : Data := ((((((0,k),T),a),0),0),0)
def basePt (k T : ℝ) : Triple := ((0,k),T)
def cone := {p : Triple | 0 < p.1.1}

def coeff (c : ℝ) (y : Triple) := (c*y.1.1)^2*y.1.2
def shape (c : ℝ) (y : Triple) := q₀ (coeff c y)
def star (c : ℝ) (y : Triple) := y.1.1^2*y.1.2 / Mixed.gain (coeff c y)
def raw (c : ℝ) (y : Triple) (a G A δ : ℝ) : Family :=
  (((y.1.1,a),(y.1.2,A-y.1.1*a*shape c y),(G+star c y,δ)),y.2)
def adjust (c : ℝ) (x : Data) : Family :=
  raw c x.1.1.1.1 x.1.1.1.2 x.1.1.2 x.1.2 x.2
def baseOf (x : Family) : Triple := ((x.1.m,x.1.k),x.2)
def center (c : ℝ) (x : Family) : Data :=
  ((((baseOf x,x.1.a),x.1.g-star c (baseOf x)),x.1.b+x.1.m*x.1.a*shape c (baseOf x)),x.1.δ)

@[simp] lemma coeff0 (c k T : ℝ) : coeff c (basePt k T) = 0 := by simp [coeff,basePt]
@[simp] lemma shape0 (c k T : ℝ) : shape c (basePt k T) = 1 := by norm_num [shape,q₀]
@[simp] lemma star0 (c k T : ℝ) : star c (basePt k T) = 0 := by simp [star,basePt]
@[simp] lemma adjust0 (c a k T : ℝ) : adjust c (seed a k T) = (atLimit a k,T) := by
  simp only [seed,adjust,raw,show ((0,k),T) = basePt k T from rfl,star0]
  simp [basePt,atLimit]
@[simp] lemma center0 (c a k T : ℝ) : center c (atLimit a k,T) = seed a k T := by
  simp only [center,show baseOf (atLimit a k,T) = basePt k T from rfl,star0]
  simp [seed,atLimit,Settings.m,Settings.a,Settings.g,Settings.b,Settings.δ,basePt]
@[simp] lemma adjust_center (c : ℝ) (x : Family) : adjust c (center c x) = x := by
  simp only [adjust,center,raw,baseOf,add_sub_cancel_right,sub_add_cancel]

@[fun_prop] lemma coeff_c {r : ℕ∞ω} (c : ℝ) : ContDiff ℝ r (coeff c) := by
  unfold coeff;fun_prop
@[fun_prop] lemma baseOf_c {r : ℕ∞ω} : ContDiff ℝ r baseOf := by
  unfold baseOf Settings.m Settings.k;fun_prop

lemma shape_c (c k T : ℝ) (n : ℕ) :
    ContDiffAt ℝ n (shape c) (basePt k T) := by
  have h : ContDiffAt ℝ n q₀ (coeff c (basePt k T)) := by
    rw [coeff0];unfold q₀;fun_prop (disch := norm_num)
  exact h.comp _ (f := coeff c) (coeff_c c).contDiffAt

lemma star_c (c k T : ℝ) (n : ℕ) :
    ContDiffAt ℝ n (star c) (basePt k T) := by
  have h : ContDiffAt ℝ n Mixed.gain (coeff c (basePt k T)) := by
    rw [coeff0];exact Mixed.gain_smooth.of_le (by simp)
  exact ((contDiffAt_fst.fst.pow 2).mul contDiffAt_fst.snd).div
    (h.comp _ (f := coeff c) (coeff_c c).contDiffAt) (by rw [coeff0,Mixed.gain_zero];norm_num)

lemma adjust_c (c a k T : ℝ) (n : ℕ) :
    ContDiffAt ℝ n (adjust c) (seed a k T) := by
  have hs := (shape_c c k T n).comp (seed a k T) (f := fun x : Data => x.1.1.1.1)
    contDiffAt_fst.fst.fst.fst
  have hg := (star_c c k T n).comp (seed a k T) (f := fun x : Data => x.1.1.1.1)
    contDiffAt_fst.fst.fst.fst
  unfold adjust raw
  fun_prop

lemma center_c (c a k T : ℝ) (n : ℕ) :
    ContDiffAt ℝ n (center c) (atLimit a k,T) := by
  have hs := (shape_c c k T n).comp (atLimit a k,T) (f := baseOf) baseOf_c.contDiffAt
  have hg := (star_c c k T n).comp (atLimit a k,T) (f := baseOf) baseOf_c.contDiffAt
  unfold center Settings.m Settings.a Settings.b Settings.g Settings.δ
  fun_prop

end CrossZero.UpperArc.Center
