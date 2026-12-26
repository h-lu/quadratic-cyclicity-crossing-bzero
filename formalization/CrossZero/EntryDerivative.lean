module

public import CrossZero.EntryRates

@[expose] public section

/-! The transverse derivative of the actual landing tail. First
keep the identity multiplied by π so it remains true at a stop. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Horizontal
open Saddle
variable {n N : ℕ} {K : Set BasePoint} {b : Chart K n} {c y ε : ℝ} {p : Settings}
  {V : Foot → ℝ} {w : Weight b N}

lemma Chart.entry_pos (hm : 0 < p.m) (hy : p.m*y ∈ Ioo (0:ℝ) 1)
    (ha : allowed b c p (p.m*y) 1) : 0 < b.speedIn c (p,y) := by
  rw [Chart.speedIn,foot_eq hm]
  exact pos_of_mul_pos_right (ha _ (left_mem_Icc.mpr hy.2.le)) hy.1.le

namespace Weight.Valid
variable (h : w.Valid c p ε)
include h

lemma factor_law (hy : p.m*y ∈ Ioo (0:ℝ) 1) :
    ∃ a, HasDerivAt (fun t => w.factor c (p,t)) a y ∧
      b.speedIn c (p,y)*(y*a) = b.decayIn c (p,y)*w.factor c (p,y) := by
  have hm := h.ready.ratio
  obtain ⟨a,ha,he⟩ := w.equation h.transport hm.le hy.1 (h.box _ (Ioo_subset_Icc_self hy))
  have hf := (ha.comp y ((hasDerivAt_id' y).const_mul p.m)).div_const (w.normValue c p)
  refine ⟨_,hf.congr_of_eventuallyEq (Eventually.of_forall fun t => w.factor_eq hm c t),?_⟩
  rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hy.2.le),mul_zero,
    _root_.sub_zero,Chart.heightSpeed] at he
  rw [Chart.speedIn,Chart.decayIn,foot_eq hm,w.factor_eq hm]
  simp only [mul_one]
  rw [← mul_div_assoc,← mul_div_assoc,← mul_div_assoc]
  congr 1
  linear_combination he

lemma through_law (hy : p.m*y ∈ Ioo (0:ℝ) 1) (hv : 0 < V (p,y))
    (hV : ContDiffAt ℝ (n+1:ℕ) V (p,y)) :
    ∃ a, HasDerivAt (fun t => w.through c V (p,t)) a y ∧
      b.speedIn c (p,y)*(y*a) = b.L c V (p,y)*w.through c V (p,y) := by
  obtain ⟨a,ha,he⟩ := h.factor_law hy
  refine ⟨_,(lastD_eq hV).mul ha,?_⟩
  dsimp only [Chart.L,through,dot]
  have hh := hv.ne'
  field_simp
  linear_combination V (p,y)*he

lemma tail_law (hy : p.m*y ∈ Ioo (0:ℝ) 1) (hv : 0 < V (p,y))
    (hV : ContDiffAt ℝ (n+1:ℕ) V (p,y))
    (hf : ContDiffAt ℝ (n+1:ℕ) (b.finish c) (w.target c V (p,y))) :
    b.speedIn c (p,y)*dot (w.tail c V) (p,y) =
    lastD (b.finish c) (w.target c V (p,y))*w.through c V (p,y)*b.L c V (p,y) := by
  obtain ⟨a,ha,he⟩ := h.through_law hy hv hV
  have hd := ((lastD_eq hf).comp y ha).sub_const (b.floor c p)
  have hh : lastD (w.tail c V) (p,y) =
      lastD (b.finish c) (w.target c V (p,y))*a := hd.deriv
  rw [dot,hh]
  dsimp only
  linear_combination lastD (b.finish c) (w.target c V (p,y))*he

lemma dot_tail (hy : p.m*y ∈ Ioo (0:ℝ) 1) (hv : 0 < V (p,y))
    (hV : ContDiffAt ℝ (n+1:ℕ) V (p,y))
    (hf : ContDiffAt ℝ (n+1:ℕ) (b.finish c) (w.target c V (p,y)))
    (hπ : 0 < b.speedIn c (p,y)) :
    dot (w.tail c V) (p,y) =
    lastD (b.finish c) (w.target c V (p,y))*w.through c V (p,y)*b.L c V (p,y) /
      b.speedIn c (p,y) :=
  (eq_div_iff hπ.ne').mpr ((mul_comm _ _).trans (h.tail_law hy hv hV hf))

lemma derivative_pos (hy : p.m*y ∈ Ioo (0:ℝ) 1) (hv : 0 < V (p,y))
    (hV : ContDiffAt ℝ (n+1:ℕ) V (p,y))
    (hf : ContDiffAt ℝ (n+1:ℕ) (b.finish c) (w.target c V (p,y)))
    (hd : 0 < lastD (b.finish c) (w.target c V (p,y))) (hl : 0 < b.L c V (p,y))
    (ha : allowed b c p (p.m*y) 1) : 0 < lastD (w.tail c V) (p,y) := by
  have hπ := Chart.entry_pos h.ready.ratio hy ha
  have hw : 0 < w.through c V (p,y) :=
    mul_pos hv ((h.factor_pos_iff ⟨hy.1,hy.2.le⟩).mpr ha)
  have h' : 0 < dot (w.tail c V) (p,y) := by
    rw [h.dot_tail hy hv hV hf hπ]
    exact div_pos (mul_pos (mul_pos hd hw) hl) hπ
  exact pos_of_mul_pos_right h' (le_of_lt (pos_of_mul_pos_right hy.1 h.ready.ratio.le))

end Weight.Valid
end CrossZero.Horizontal
