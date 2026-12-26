module

public import CrossZero.AfterTrace

@[expose] public section

/-! Read the projected label at any interior cut close enough to
the limiting endpoint. Constancy follows from the horizontal
field identity along the same limiting trajectory. -/
noncomputable section
open Set Filter Topology Real
open scoped ContDiff
namespace CrossZero.UpperArc.Double.After
open Horizontal Fiber Equator Pole
open Saddle hiding ref tip
variable {a c l t s u v r e U V κ : ℝ} {p : Settings} {x : Family} {z : Plane}
  {K : Set BasePoint} {n : ℕ} {b : Chart K n} {g : Sector c κ}

lemma chi_zero (ha : 0 < a) (he : e ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo e 1)
    (hv : b.Valid (image c a e t)) :
    HasDerivAt (fun t => Section.chi b c baseP (curve a e t)) 0 t := by
  have hz := curve_left ha he ht.2
  have hp : 0 < fastClock (curve a e t) :=
    mul_pos (ratio_pos hz) (div_pos
      (sub_pos.mpr (increasing ha he.2 ht.2 ht.1)) (T_pos ha he))
  rw [← curve_encode c ha he ht.2] at hv
  have hj := Section.chi_jet (a := -2) (k := 1) hz hv
  have hx := hj.eq
  rw [map_smul,smul_eq_mul] at hx
  have hx' := (mul_eq_zero.mp hx).resolve_left hp.ne'
  have hd := hj.diff.hasFDerivAt.comp_hasDerivAt t (curve_d ha he ht.2)
  rw [map_smul,hx',smul_zero] at hd
  exact hd

def rangeOK (b : Chart K n) (c a e r : ℝ) := ∀ t ∈ Icc e r, b.Valid (image c a e t)

lemma projected (ha : 0 < a) (he : e ∈ Ioo (0:ℝ) 1) (hr : r ∈ Ioo e 1)
    (hv : rangeOK b c a e r) :
    Section.label b c baseP (curve a e r) = e := by
  let f (t) := Section.chi b c baseP (curve a e t)
  have hc : ContinuousOn f (Icc e r) := by
    intro t ht
    have ht' := ht.2.trans_lt hr.2
    have hd := curve_d ha he ht'
    have hu := hv t ht
    rw [← curve_encode c ha he ht'] at hu
    have hi : ContinuousAt (fun u => encode c baseP (curve a e u)) t :=
      (encode_c (r := 1) c baseP (curve_left ha he ht')).continuousAt.comp
        (f := fun u => (baseP,curve a e u)) (continuousAt_const.prodMk hd.continuousAt)
    exact (hu.regular.continuousAt.comp
      (f := fun u => encode c baseP (curve a e u)) hi).snd.fst.snd.snd.continuousWithinAt
  obtain ⟨u,_,hu⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hr.1 hc
    (fun t ht => chi_zero ha he ⟨ht.1,ht.2.trans hr.2⟩ (hv _ (Ioo_subset_Icc_self ht)))
  have hq : f r = f e := sub_eq_zero.mp
    ((div_eq_zero_iff.mp hu.symm).resolve_right (sub_ne_zero.mpr hr.1.ne'))
  have hy : (curve a e e).2 = 0 := by simp [curve]
  unfold f at hq
  have heq : Section.chi b c baseP (curve a e e) = 1/(1+UpperArc.ratio (curve a e e)) :=
    Section.chi_edge b c (-2) 1 _ hy
  rw [Section.chi_eq b c _ (curve_left ha he hr.2),heq,
    curve_ratio ha he he.2,footR_eq ha he.2,one_div,one_div,inv_inj,add_right_inj] at hq
  exact hq

lemma label_eq (ha : 0 < a) (he : e ∈ Ico (0:ℝ) 1) (hr : r ∈ Ioo e 1)
    (hv : rangeOK b c a e r) :
    footR a e r*exp (b.theta (image c a e r)) = e := by
  rcases he.1.eq_or_lt with hy|hy
  · rw [← hy,footR,T_zero,zero_div,zero_mul]
  have he' : e ∈ Ioo (0:ℝ) 1 := ⟨hy,he.2⟩
  have hh := projected ha he' hr hv
  rw [Section.label,curve_ratio ha he' hr.2,curve_encode c ha he' hr.2] at hh
  exact hh

end CrossZero.UpperArc.Double.After
