module

public import CrossZero.EquatorField

@[expose] public section

/-! A compact time interval in the angular coordinate.
The limiting first integral determines the entire reference path. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Equator
open Horizontal Fiber
variable {p : Settings} {c s a u T : ℝ} {z : Plane} {x : Family}

abbrev Local := Trial × Plane
def flow (c : ℝ) (y : Local) := y.1.2 • step c y.1.1 y.2
def domain (c : ℝ) := {y : Local | 0 < y.1.1.2+y.2.2 ∧ 0 < speed c y.1.1 y.2 ∧
    (c*y.1.1.1.m)^2*y.1.1.2 < y.2.2}

lemma vec_c {r : ℕ∞ω} (c : ℝ) : ContDiff ℝ r (fun y : Local => vec c y.1.1 y.2) := by
  unfold vec X Settings.a Settings.m Settings.δ Settings.k Settings.b Settings.g
  fun_prop

lemma speed_c {r : ℕ∞ω} (c : ℝ) (y : Local) (h : 0 < y.1.1.2+y.2.2) :
    ContDiffAt ℝ r (fun z : Local => speed c z.1.1 z.2) y :=
  ((vec_c c).contDiffAt.fst.add (contDiffAt_snd.fst.mul (vec_c c).contDiffAt.snd)).neg.div
    (contDiffAt_fst.fst.snd.add contDiffAt_snd.snd) h.ne'

lemma domain_open (c : ℝ) : IsOpen (domain c) := by
  rw [isOpen_iff_mem_nhds]
  intro y hy
  have h : Continuous (fun y : Local => (c*y.1.1.1.m)^2*y.1.1.2) := by unfold Settings.m;fun_prop
  exact ((continuousAt_fst.fst.snd.add continuousAt_snd.snd).eventually (lt_mem_nhds hy.1)).and
    (((speed_c (r := 1) c _ hy.1).continuousAt.eventually (lt_mem_nhds hy.2.1)).and
      (h.continuousAt.eventually_lt continuousAt_snd.snd hy.2.2))

lemma flow_c {r : ℕ∞ω} (c : ℝ) (y : Local) (h : y ∈ domain c) :
    ContDiffAt ℝ r (flow c) y :=
  contDiffAt_fst.snd.smul (contDiffAt_const.prodMk
    ((vec_c c).contDiffAt.snd.div (speed_c c y h.1) h.2.1.ne'))

def W (a s u : ℝ) := (s+1)*Real.exp (-I a 1 u)-s
def path (a s u t : ℝ) : Plane := (u*t,W a s (u*t))

@[simp] lemma W_zero (a u : ℝ) : W a 0 u = Real.exp (-I a 1 u) := by simp [W]

lemma W_deriv (h : Clear a 1 u) (s : ℝ) :
    HasDerivAt (W a s) (-u*(s+W a s u)/D a 1 u) u := by
  refine ((h.I_deriv.neg.exp.const_mul (s+1)).sub_const s).congr_deriv ?_
  rw [W,time,Pi.neg_apply]
  ring

lemma W_height (hs : 0 < s) (a u : ℝ) :
    W a s u/s = height a 1 (1/s) u := by
  have hh := base_level 1 (1/s) (I a 1 u)
  rw [W,height,div_eq_iff hs.ne']
  simp only [base,one_mul,neg_mul] at hh
  field_simp at hh
  linarith

lemma reference_of_clear (c : ℝ) (hd : Clear a 1 u) (hs : 0 ≤ s) (hu : 0 < u) (hw : 0 < W a s u) :
    Arc (flow c) (domain c) ((ref a,s),u) (start c (ref a,s)) (path a s u) := by
  have hi (t) (ht : t ∈ Icc (0:ℝ) 1) : u*t ∈ Icc 0 u :=
    ⟨mul_nonneg hu.le ht.1,mul_le_of_le_one_right hu.le ht.2⟩
  have hh (t) (ht : t ∈ Icc (0:ℝ) 1) : 0 < W a s (u*t) := by
    have he := hd.mono.monotoneOn (hi t ht) (right_mem_Icc.mpr hu.le) (hi t ht).2
    exact hw.trans_le (sub_le_sub (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg he)) (by linarith : 0 ≤ s+1)) le_rfl)
  refine ⟨by simp [path,W,start,ref],fun t ht => ?_,fun t ht => ?_⟩
  · have hz : 0 < s+(path a s u t).2 := add_pos_of_nonneg_of_pos hs (hh t ht)
    refine ⟨hz,?_,?_⟩
    · change 0 < speed c (ref a,s) (path a s u t)
      rw [speed_face _ _ _ hz]
      exact mul_pos (hh t ht) (hd.below (hi t ht)).pos
    · simpa [ref,path] using hh t ht
  · have he : HasDerivAt (fun r => u*r) u t := by simpa using (hasDerivAt_id' t).const_mul u
    refine (he.prodMk ((W_deriv (hd.below (hi t ht)) s).comp t he)).congr_deriv ?_
    change (_,_) = u • step c (ref a,s) (path a s u t)
    rw [step_face _ _ _ (add_pos_of_nonneg_of_pos hs (hh t ht)) (hh t ht)]
    exact Prod.ext (mul_one u).symm (mul_comm _ _)

lemma reference (c : ℝ) (ha : -2 < a) (hs : 0 ≤ s) (hu : 0 < u) (hw : 0 < W a s u) :
    Arc (flow c) (domain c) ((ref a,s),u) (start c (ref a,s)) (path a s u) :=
  reference_of_clear c (clear ha hu.le) hs hu hw

end CrossZero.UpperArc.Equator
