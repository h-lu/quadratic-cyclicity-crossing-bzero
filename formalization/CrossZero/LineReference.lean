module

public import CrossZero.LineFlow

@[expose] public section

/-! Explicit reference flow and transversality of late normal
sections along the straight branch. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff unitInterval
namespace CrossZero.UpperArc.Bridge
open Horizontal Fiber
variable {n : ℕ} {K : Set BasePoint} {a c k l s T : ℝ} {b : Chart K n}

def rayPoint (k l T s : ℝ) := line k l (level k T (s/l))
def stop (k l T : ℝ) := l*E k T

lemma ray_start (k l T : ℝ) : rayPoint k l T 0 = line k l T := by simp [rayPoint,level,drop]
lemma ray_stop (h : Ray a k l) (ht : Regular k T) :
    rayPoint k l T (stop k l T) = line k l 0 := by
  rw [rayPoint,stop,mul_div_cancel_left₀ _ h.pos.ne',ht.level_end]

lemma ray_deriv (h : Ray a k l) (T s : ℝ) :
    HasDerivAt (rayPoint k l T) (linear a k (rayPoint k l T s)) s := by
  have hd := (drop_deriv k (s/l)).comp s ((hasDerivAt_id' s).div_const l)
  have hh : HasDerivAt (fun t => level k T (t/l)) (-base k (level k T (s/l))/l) s := by
    apply ((hd.const_mul (base k T)).const_sub T).congr_deriv
    rw [base_level];ring
  exact ((line_deriv k l _).scomp s hh).congr_deriv (h.tangent _).symm

lemma ray_height (h : Ray a k l) (ht : Regular k T) (hs : s < stop k l T) :
    0 < (rayPoint k l T s).2 :=
  ht.level_end.symm.trans_lt (ht.level_anti ((div_lt_iff₀ h.pos).mpr
    (by rw [mul_comm];exact hs)))

lemma ray_left (h : Ray a k l) (ht : Regular k T) (s : ℝ) :
    (rayPoint k l T s).1 < 0 :=
  line_left h.pos (by rw [base_level];exact mul_pos ht.2 (Real.exp_pos _))

lemma reference (c : ℝ) (h : Ray a k l) (ht : Regular k T) (hs : s ∈ Ioo 0 (stop k l T)) :
    Arc (rhs c) (domain c) (atLimit a k,s) (line k l T)
      (fun t => rayPoint k l T (s*t)) := by
  have hp (t) (hh : t ∈ I) := ray_height h ht ((mul_le_of_le_one_right hs.1.le hh.2).trans_lt hs.2)
  refine ⟨by rw [mul_zero,ray_start],fun t hh => ?_,fun t hh => ?_⟩
  · change (c*(atLimit a k).m)^2 < _
    simpa using hp t hh
  rw [evaluated c s a k _ (hp t hh)]
  simpa only [mul_one] using! (ray_deriv h T (s*t)).scomp t ((hasDerivAt_id' t).const_mul s)

lemma finish_ray (c : ℝ) (h : Ray a k l) (ht : Regular k T) (hs : s ∈ Ioo 0 (stop k l T)) :
    finish c ((atLimit a k,s),line k l T) = rayPoint k l T s := by
  simpa [finish] using (reference c h ht hs).end_eq (rhs_c (j := 1) c)

def along (b : Chart K n) (c a k l T s : ℝ) :=
  Section.normal b c (atLimit a k) (rayPoint k l T s)

lemma along_slope (h : Ray a k l) (ht : Regular k T) (hs : s < stop k l T)
    (hv : Section.near b c (atLimit a k) (rayPoint k l T s)) :
    0 < along b c a k l T s ∧ ∃ d < 0, HasDerivAt (along b c a k l T) d s := by
  have hx := ray_left h ht s
  have hy := ray_height h ht hs
  have hp := ratio_pos hx
  have hf : 0 < fastClock (rayPoint k l T s) := mul_pos hp hy
  have hv' : 0 < along b c a k l T s := by
    rw [along,Section.normal_formula,verticalScale]
    positivity
  have hj := Section.normal_jet hx hv.here
  have he := hj.eq
  rw [map_smul,smul_eq_mul] at he
  exact ⟨hv',_,neg_of_mul_neg_right (he.trans_lt (neg_neg_of_pos hv')) hf.le,
    hj.diff.hasFDerivAt.comp_hasDerivAt s (ray_deriv h T s)⟩

end CrossZero.UpperArc.Bridge
