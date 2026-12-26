module

public import CrossZero.Horizontal

@[expose] public section

/-! Factor the invariant graph at the corner by solving for the two
bounded coefficient functions directly. No division by m+u or the
drift parameter occurs in this construction. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Horizontal
open Fiber

abbrev Coeff := Point → Plane

def pre (x : Point) := x.1^3*x.2.1.δ*x.2.u^2
def value (x : Point) (v : Plane) :=
  pre x * (x.2.1.m*(1+v.1)+x.2.u*(1+v.2))

def graph (A : Point → Plane) (x : Point) := value x (A x)

def drive (A : Point → Plane) (x : Point) := W x.1 x.2 (graph A x)

def reversed (q : ℝ × BasePoint × Plane) : BasePoint × Plane :=
  let y := q.2.1
  let v := q.2.2
  let r := W q.1 y (value (q.1,y) v)
  (-r • Z y,v.1 + y.χ*r*(1+v.1),v.2 + (1+y.χ)*r*(1+v.2))

def dz {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Point → E) (x : Point) :=
  fderiv ℝ f x (0,Z x.2)

def correctionPair (A : Point → Plane) (x : Point) : Plane :=
  (x.2.χ*(1+(A x).1)+(dz A x).1,(1+x.2.χ)*(1+(A x).2)+(dz A x).2)

def excess (A : Point → Plane) (x : Point) :=
  pre x * (x.2.1.m*(correctionPair A x).1+x.2.u*(correctionPair A x).2)

variable {r : ℕ∞ω} {n : ℕ} {A : Point → Plane} {K : Set BasePoint}

@[fun_prop] lemma pre_c : ContDiff ℝ r pre := by
  unfold pre Settings.δ BasePoint.u
  fun_prop

lemma graph_c (ha : ContDiff ℝ r A) : ContDiff ℝ r (graph A) := by
  unfold graph value BasePoint.u Settings.m
  fun_prop

lemma drive_c (ha : ContDiff ℝ r A) : ContDiff ℝ r (drive A) :=
  cmW_comp contDiff_fst contDiff_snd (graph_c ha)

lemma reversed_c : ContDiff ℝ r reversed := by
  have hc : ContDiff ℝ r (fun q : ℝ × BasePoint × Plane =>
      W q.1 q.2.1 (value (q.1,q.2.1) q.2.2)) := by
    apply cmW_comp contDiff_fst contDiff_snd.fst
    unfold value Settings.m BasePoint.u
    fun_prop
  have hz : ContDiff ℝ r (fun q : ℝ × BasePoint × Plane => Z q.2.1) :=
    cmZ.comp contDiff_snd.fst
  have hχ : ContDiff ℝ r (fun q : ℝ × BasePoint × Plane => q.2.1.χ) := contDiff_snd.fst.snd.snd
  have h1 : ContDiff ℝ r (fun _ : ℝ × BasePoint × Plane => (1:ℝ)) := contDiff_const
  exact (hc.neg.smul hz).prodMk
    ((contDiff_snd.snd.fst.add ((hχ.mul hc).mul (h1.add contDiff_snd.snd.fst))).prodMk
      (contDiff_snd.snd.snd.add (((h1.add hχ).mul hc).mul (h1.add contDiff_snd.snd.snd))))

lemma reversed_zero (y : BasePoint) (v : Plane) : reversed (0,y,v) = (0,v) := by
  simp [reversed,W,value,pre]

lemma dz_c {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Point → E}
    (h : ContDiff ℝ (n+1 : ℕ) f) : ContDiff ℝ n (dz f) := by
  exact (h.fderiv_right (m := n) (by simp)).clm_apply
    (contDiff_const.prodMk (cmZ.comp contDiff_snd))

lemma correction_c (ha : ContDiff ℝ (n+1 : ℕ) A) : ContDiff ℝ n (correctionPair A) := by
  have hd := dz_c ha
  have hh := ha.of_le (show (n : ℕ∞ω) ≤ ↑(n+1 : ℕ) by exact_mod_cast Nat.le_succ n)
  unfold correctionPair BasePoint.χ
  fun_prop

lemma excess_c (ha : ContDiff ℝ (n+1 : ℕ) A) : ContDiff ℝ n (excess A) := by
  have hd := correction_c ha
  unfold excess BasePoint.u Settings.m
  fun_prop

theorem solve (hK : IsCompact K) (n : ℕ) :
    ∃ A, Section reversed K (n+1) (1/2) A :=
  param_graph (still BasePoint) hK (by norm_num) (fun _ _ _ _ => reversed_c.contDiffAt)
    (fun y _ v _ => reversed_zero y v)

lemma section_pair {c : ℝ} {y : BasePoint} (h : sectionTangent reversed A c y) :
    drive A (c,y) • correctionPair A (c,y) = -A (c,y) := by
  let x := (c,y)
  have hh : fderiv ℝ A x (-drive A x • ((0:ℝ),Z y)) =
      ((A x).1+y.χ*drive A x*(1+(A x).1),(A x).2+(1+y.χ)*drive A x*(1+(A x).2)) := by
    rw [Prod.smul_mk,smul_zero]
    exact h
  rw [map_smul] at hh
  change -drive A x • dz A x = _ at hh
  have h1 := congrArg Prod.fst hh
  have h2 := congrArg Prod.snd hh
  change drive A x • correctionPair A x = -A x
  simp only [correctionPair,Prod.ext_iff,Prod.smul_fst,Prod.smul_snd,Prod.fst_neg,Prod.snd_neg,
    smul_eq_mul] at *
  constructor
  · linear_combination -h1
  · linear_combination -h2

end CrossZero.Horizontal
