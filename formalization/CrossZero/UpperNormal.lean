module

public import CrossZero.ProjectionFoot

@[expose] public section

/-! On the terminal portion of the limiting trajectory the
projected normal coordinate is positive and transverse. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.UpperArc.Section
open Horizontal Fiber
variable {n : ℕ} {K : Set BasePoint} {z : Plane} {c a k s T : ℝ} {b : Chart K n}

def along (b : Chart K n) (c a k T s : ℝ) :=
  normal b c (atLimit a k) (trace a k T s)

lemma normal_formula (b : Chart K n) (c a k : ℝ) (z : Plane) :
    normal b c (atLimit a k) z = verticalScale z*Real.exp (b.tau (encode c (atLimit a k) z)) := by
  rw [normal,Chart.rect_eq]
  change (verticalScale z-Horizontal.graph b.A (c,atFoot (atLimit a k,ratio z)))*
    Real.exp _ = _
  rw [graph_limit,_root_.sub_zero]

lemma endpoint (b : Chart K n) (c a : ℝ) (h : Regular k T) :
    along b c a k T (root a k (E k T)) = 0 := by
  rw [along,h.trace_end,normal_formula]
  simp [verticalScale]

lemma along_pos (b : Chart K n) (c : ℝ) (h : Regular k T)
    (hs : s ∈ Ioo (0:ℝ) (root a k (E k T))) : 0 < along b c a k T s := by
  rw [along,normal_formula]
  have h₁ := ratio_pos (h.trace_left a hs.1)
  have h₂ : 0 < (trace a k T s).2 := h.height_pos a (Ioo_subset_Ico_self hs)
  unfold verticalScale
  positivity

lemma along_c (b : Chart K n) (c : ℝ) (h : Regular k T)
    (hs : s ∈ Ioc (0:ℝ) (root a k (E k T))) : ContinuousAt (along b c a k T) s := by
  have hc := ((root_spec a k h.E_pos).1.below (Ioc_subset_Icc_self hs)).trace_deriv T
  exact (normal_c b c _ (h.trace_left a hs.1)).continuousAt.comp
    (f := fun u => (atLimit a k,trace a k T u)) (continuousAt_const.prodMk hc.continuousAt)

lemma normal_jet (hz : z.1 < 0) (hv : b.Valid (encode c (atLimit a k) z)) :
    Jet (normal b c (atLimit a k)) z (fastClock z • linear a k z)
      (-normal b c (atLimit a k) z) := by
  have hi := (hv.forward.comp (encode_jet a k c hz)).snd.snd
  refine hi.change ?_
  rw [Chart.model_eq]
  have hd : b.decay (c,atFoot (atLimit a k,label b c (atLimit a k) z)) = 1 :=
    b.decayIn_base _ _ _ _
  rw [rect b c (atLimit a k) hz]
  simp only [hd,neg_mul,one_mul]

lemma along_deriv (h : Regular k T) (hs : s ∈ Ioo (0:ℝ) (root a k (E k T)))
    (hv : b.Valid (encode c (atLimit a k) (trace a k T s))) :
    ∃ d < 0, HasDerivAt (along b c a k T) d s := by
  have hc := (root_spec a k h.E_pos).1.below (Ioo_subset_Icc_self hs)
  have hh := h.trace_left a hs.1
  have hp : 0 < fastClock (trace a k T s) :=
    mul_pos (ratio_pos hh) (h.height_pos a (Ioo_subset_Ico_self hs))
  have hj := normal_jet hh hv
  have he := hj.eq
  rw [map_smul,smul_eq_mul] at he
  have he' := neg_of_mul_neg_right (he.trans_lt (neg_neg_of_pos (along_pos b c h hs))) hp.le
  have hd := hj.diff.hasFDerivAt.comp_hasDerivAt s (hc.trace_deriv T)
  rw [map_smul,smul_eq_mul] at hd
  exact ⟨_,mul_neg_of_pos_of_neg (inv_pos.mpr hc.pos) he',hd⟩

end CrossZero.UpperArc.Section
