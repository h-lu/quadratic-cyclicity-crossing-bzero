module

public import CrossZero.UpperInterface

@[expose] public section

/-! The projected limiting foot can be read at any sufficiently
late point of the upper trajectory, not only at Y=0. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc
open Horizontal Fiber
variable {n : ℕ} {K : Set BasePoint} {z : Plane} {c a k s T : ℝ} {b : Chart K n}

namespace Section

def chi (b : Chart K n) (c : ℝ) (p : Settings) (z : Plane) :=
  (b.rect (encode c p z)).2.1.χ

lemma chi_eq (b : Chart K n) (c : ℝ) (p : Settings) (hz : z.1 < 0) :
    chi b c p z = 1/(1+label b c p z) := by rw [chi,rect b c p hz];rfl

lemma chi_jet (hz : z.1 < 0) (hv : b.Valid (encode c (atLimit a k) z)) :
    Jet (chi b c (atLimit a k)) z (fastClock z • linear a k z) 0 := by
  have hi := (hv.forward.comp (encode_jet a k c hz)).snd.fst.snd.snd
  refine hi.change ?_
  have hh : b.pi (c,atFoot (atLimit a k,label b c (atLimit a k) z)) = 0 :=
    b.speedIn_base _ _ _ _
  rw [rect b c (atLimit a k) hz,Chart.model_eq]
  simp only [hh,zero_smul]
  rfl

lemma chi_stationary (h : Regular k T)
    (hs : s ∈ Ioo (0:ℝ) (root a k (E k T)))
    (hv : b.Valid (encode c (atLimit a k) (trace a k T s))) :
    HasDerivAt (fun t => chi b c (atLimit a k) (trace a k T t)) 0 s := by
  have hc := (root_spec a k h.E_pos).1.below (Ioo_subset_Icc_self hs)
  have hh := h.trace_left a hs.1
  have hp : 0 < fastClock (trace a k T s) :=
    mul_pos (ratio_pos hh) (h.height_pos a (Ioo_subset_Ico_self hs))
  have hj := chi_jet hh hv
  have he := hj.eq
  rw [map_smul,smul_eq_mul] at he
  have he' := (mul_eq_zero.mp he).resolve_left hp.ne'
  have hd := hj.diff.hasFDerivAt.comp_hasDerivAt s (hc.trace_deriv T)
  rw [map_smul,he',smul_zero] at hd
  exact hd

lemma graph_limit (b : Chart K n) (c a k R : ℝ) :
    Horizontal.graph b.A (c,atFoot (atLimit a k,R)) = 0 := by
  simp [Horizontal.graph,value,pre,atFoot,atLimit,Settings.δ]

lemma chi_edge (b : Chart K n) (c a k : ℝ) (z : Plane) (hy : z.2 = 0) :
    chi b c (atLimit a k) z = 1/(1+ratio z) := by
  have he := b.rect_graph c (atFoot (atLimit a k,ratio z))
  rw [graph_limit] at he
  rw [chi,encode,show verticalScale z = 0 by simp [verticalScale,hy],he]
  rfl

lemma exact_label (h : Regular k T) (hs : s ∈ Ioo (0:ℝ) (root a k (E k T)))
    (hv : ∀ t ∈ Icc s (root a k (E k T)), b.Valid (encode c (atLimit a k) (trace a k T t))) :
    label b c (atLimit a k) (trace a k T s) = foot a k T := by
  let S := root a k (E k T)
  let f (t) := chi b c (atLimit a k) (trace a k T t)
  have hc : ContinuousOn f (Icc s S) := by
    intro t ht
    have h0 := hs.1.trans_le ht.1
    have hd := ((root_spec a k h.E_pos).1.below ⟨h0.le,ht.2⟩).trace_deriv T
    have he : ContinuousAt (fun u => encode c (atLimit a k) (trace a k T u)) t :=
      (encode_c (r := 1) c (atLimit a k) (h.trace_left a h0)).continuousAt.comp
        (f := fun u => (atLimit a k,trace a k T u)) (continuousAt_const.prodMk hd.continuousAt)
    exact ((hv _ ht).regular.continuousAt.comp
      (f := fun u => encode c (atLimit a k) (trace a k T u)) he).snd.fst.snd.snd.continuousWithinAt
  obtain ⟨u,_,hu⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hs.2 hc
    (fun t ht => chi_stationary h ⟨hs.1.trans ht.1,ht.2⟩ (hv _ (Ioo_subset_Icc_self ht)))
  have he : f S = f s := sub_eq_zero.mp
    ((div_eq_zero_iff.mp hu.symm).resolve_right (sub_ne_zero.mpr hs.2.ne'))
  dsimp only [f,S] at he
  rw [chi_eq b c _ (h.trace_left a hs.1),h.trace_end,chi_edge b c a k _ rfl] at he
  have hr : ratio (-root a k (E k T),0) = foot a k T := by simp [ratio,foot]
  rw [hr,one_div,one_div,inv_inj,add_right_inj] at he
  exact he.symm

end Section
end CrossZero.UpperArc
