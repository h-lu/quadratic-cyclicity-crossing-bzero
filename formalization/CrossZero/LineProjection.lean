module

public import CrossZero.LineLimit

@[expose] public section

/-! On a limiting separatrix the projected label is exactly the
reciprocal of its horizontal endpoint, independently of the section. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Section
open Horizontal Fiber
variable {n : ℕ} {K : Set BasePoint} {c a k l y : ℝ} {b : Chart K n}

lemma line_chi (h : Ray a k l) (hy : Regular k y)
    (hv : b.Valid (encode c (atLimit a k) (line k l y))) :
    HasDerivAt (fun t => chi b c (atLimit a k) (line k l t)) 0 y := by
  have hh := line_left h.pos hy.2
  have hp : 0 < fastClock (line k l y) := mul_pos (ratio_pos hh) hy.1
  have hj := chi_jet hh hv
  have he := hj.eq
  rw [h.tangent,smul_smul,map_smul,smul_eq_mul] at he
  have hne : fastClock (line k l y)*(-base k y/l) ≠ 0 := mul_ne_zero hp.ne' hh.ne
  exact (hj.diff.hasFDerivAt.comp_hasDerivAt y (line_deriv k l y)).congr_deriv
    ((mul_eq_zero.mp he).resolve_left hne)

lemma line_valid (hv : near b c (atLimit a k) (line k l 0)) :
    ∀ᶠ y in 𝓝 (0:ℝ), 0 < base k y ∧ near b c (atLimit a k) (line k l y) := by
  have ht : ContinuousAt (fun t => (atLimit a k,line k l t)) 0 :=
    continuousAt_const.prodMk (line_c (j := 1) k l).continuous.continuousAt
  have hc : ContinuousAt (base k) 0 := by unfold base;fun_prop
  exact (hc.eventually (lt_mem_nhds (show 0 < base k 0 by simp [base]))).and
    (ht.eventually (eventually_eventually_nhds.mpr hv))

lemma line_label (h : Ray a k l) (hv : near b c (atLimit a k) (line k l 0)) :
    ∀ᶠ y in 𝓝[≥] (0:ℝ), label b c (atLimit a k) (line k l y) = l := by
  let f := fun t => chi b c (atLimit a k) (line k l t)
  have he : f 0 = 1/(1+l) := by
    rw [show f 0 = _ from chi_edge b c a k (line k l 0) rfl]
    have hp := h.pos
    rw [show ratio (line k l 0) = l by simp only [ratio,line,base,mul_zero,add_zero];field_simp]
  obtain ⟨r,hr,hi⟩ := Metric.eventually_nhds_iff.mp (line_valid hv)
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds hr)] with y h₀ h₁
  have hy : 0 ≤ y := h₀
  have ht (t : ℝ) (h' : t ∈ Icc 0 y) : 0 < base k t ∧ near b c (atLimit a k) (line k l t) :=
    hi (by rw [Real.dist_eq,_root_.sub_zero,abs_of_nonneg h'.1];exact h'.2.trans_lt h₁)
  have hc : ContinuousOn f (Icc 0 y) := by
    intro t h'
    have hz := line_left h.pos (ht _ h').1
    have hχ := (encode_c (r := 1) c (atLimit a k) hz).continuousAt.comp
      (f := fun s => (atLimit a k,line k l s)) (x := t)
      (continuousAt_const.prodMk (line_c (j := 1) k l).continuous.continuousAt)
    exact ((ht _ h').2.here.regular.continuousAt.comp
      (f := fun r => encode c (atLimit a k) (line k l r)) hχ).snd.fst.snd.snd.continuousWithinAt
  have hf : f y = f 0 := by
    rcases hy.eq_or_lt with h'|h'
    · rw [h']
    obtain ⟨t,_,hu⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) h' hc
      (fun t hh => line_chi h ⟨hh.1,(ht _ (Ioo_subset_Icc_self hh)).1⟩
        (ht _ (Ioo_subset_Icc_self hh)).2.here)
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp hu.symm).resolve_right (sub_ne_zero.mpr h'.ne'))
  rw [he] at hf
  unfold f at hf
  rw [chi_eq b c _ (line_left h.pos (ht _ (right_mem_Icc.mpr hy)).1),
    one_div,one_div,inv_inj,add_right_inj] at hf
  exact hf

end CrossZero.UpperArc.Section
