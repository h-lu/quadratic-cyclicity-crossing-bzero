module

public import CrossZero.DoubleProjection

@[expose] public section

/-! Rigidity of the strong projection on the outgoing half of the
limiting box, by a one-sided maximum principle for the squared
angular error divided by the radial coordinate. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Double
open Horizontal Fiber Equator Pole
open Saddle hiding ref tip
variable {a c l u s t v τ β w κ : ℝ} {p : Settings} {z : Plane} {x : Family}

namespace Retraction
variable (r : Retraction c)

def squared (x : Bundle) := (r.P x-x.2.2)^2 / x.2.1
def err (z : Plane) := r.squared (baseP,z)

lemma err_c : ∀ᶠ z in 𝓝 ((0:ℝ),(1:ℝ)), ContinuousAt r.err z := by
  let g (z : Plane) := r.P (baseP,z.swap)
  have hd : ContDiffAt ℝ (14+2:ℕ) g ((1:ℝ),(0:ℝ)) :=
    r.pc.comp _ (f := fun z : Plane => (baseP,z.2,z.1)) (by fun_prop)
  have hf : ContDiffAt ℝ (14+1:ℕ) (fun z : Plane => divide g z.swap) (0,1) :=
    (divide_smooth_zero (n := 14) (p := (1:ℝ)) (f := g) hd).comp (0,1) (f := fun z : Plane => (z.2,z.1)) (contDiffAt_snd.prodMk contDiffAt_fst)
  have hg : ContDiffAt ℝ 16 (fun z => r.P (baseP,z)) (0,1) :=
    r.pc.comp _ (f := fun z => (baseP,z)) (by fun_prop)
  have he : r.err = fun z : Plane => (r.P (baseP,z) - z.2)*divide g z.swap := by
    ext ⟨t,u⟩
    by_cases ht : t = 0
    · simp [err,squared,ht,r.base]
    simp [err,squared,divide,g,r.base,ht,sq,mul_div_assoc]
  rw [he]
  filter_upwards [hf.eventually (by simp),hg.eventually (by simp)] with z hz hu
  exact (hu.continuousAt.sub continuousAt_snd).mul hz.continuousAt

lemma fm (hp : 0 < v) (hu : 0 < u) :
    f v-f u = (v-u)*(1-1/(v*u)) := by
  unfold f;field_simp;ring

lemma backward (hp : 0 < r.P (baseP,t,u)) (hu : 0 < u) (ht : 0 < t) (ht' : t < 1)
    (hj : Jet r.P (baseP,t,u) (field c (baseP,t,u)) (F c (baseP,0,r.P (baseP,t,u)))) :
    HasDerivAt (fun a : ℝ => r.err (t+a*(-t),u+a*(-f u)))
      (r.err (t,u)*(2/(r.P (baseP,t,u)*u)-1)) 0 := by
  rw [F_base _ _ zero_lt_one] at hj
  have hi := Jet.identity (baseP,t,u) (field c (baseP,t,u))
  have hd := ((hj.sub hi.snd.snd).pow 2).div hi.snd.fst ht.ne'
  have hl := (UpperArc.jet_scale hd (-1)).line
  simp only [field,F_base _ _ ht',smul_eq_mul,Prod.smul_mk,smul_zero,add_zero,
    Prod.mk_add_mk,neg_mul,one_mul] at hl
  refine hl.congr_deriv ?_
  simp only [err,squared,fm hp hu]
  norm_num
  field_simp
  ring

lemma permitted_step (ht : 0 < t) (hu : 1 ≤ u) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), t+a*(-t) ∈ Icc 0 t ∧ u+a*(-f u) ∈ Icc 1 u := by
  have hg : 0 ≤ f u := div_nonneg (sq_nonneg _) (one_pos.le.trans hu)
  have ha : ∀ᶠ a in 𝓝 (0:ℝ), 1 ≤ u+a*(-f u) := by
    rcases hu.eq_or_lt with rfl|h
    · simp [f]
    exact ((show ContinuousAt (fun a : ℝ => u+a*(-f u)) 0 by fun_prop).eventually
      (lt_mem_nhds (a := (1:ℝ)) (by simpa using h))).mono fun _ h => h.le
  filter_upwards [ha.filter_mono nhdsWithin_le_nhds,Ioo_mem_nhdsGT one_pos] with a hb ha
  obtain ⟨h₁,h₂⟩ := ha
  exact ⟨⟨by nlinarith,by nlinarith⟩,hb,by nlinarith⟩

lemma rectangle {P : Plane → Prop} (h : ∀ᶠ z in 𝓝 ((0:ℝ),(1:ℝ)), P z) :
    ∀ᶠ z in 𝓝 ((0:ℝ),(1:ℝ)), ∀ y ∈ Icc 0 z.1 ×ˢ Icc 1 z.2, P y := by
  obtain ⟨e,he,hg⟩ := Metric.eventually_nhds_iff.mp h
  apply Metric.eventually_nhds_iff.mpr
  refine ⟨e,he,fun z hz y hy => hg ?_⟩
  obtain ⟨⟨ht,ht'⟩,⟨hu,hu'⟩⟩ := hy
  simp only [Prod.dist_eq,Real.dist_eq,max_lt_iff,abs_lt] at hz ⊢
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem exact_outgoing : ∀ᶠ z in 𝓝 ((0:ℝ),(1:ℝ)), 0 ≤ z.1 → 1 ≤ z.2 →
    r.P (baseP,z) = z.2 := by
  have he : ContinuousAt (fun z : Plane => (baseP,z)) (0,1) := by fun_prop
  have hp := r.pc.continuousAt.comp (f := fun z => (baseP,z)) he
  have hi : r.P (baseP,(0,1)) = 1 := r.base _ _
  have hs := r.err_c.and ((he.eventually r.law).and
    ((hp.eventually (lt_mem_nhds (a := 0) (by simp [hi]))).and
    (((hp.mul continuousAt_snd).eventually
      (gt_mem_nhds (a := 2) (by norm_num [Function.comp_def,hi]))).and
       (continuousAt_fst.eventually (gt_mem_nhds zero_lt_one)))))
  filter_upwards [rectangle hs] with z hz ht hu
  have hz' : z ∈ Icc 0 z.1 ×ˢ Icc 1 z.2 := ⟨⟨ht,le_rfl⟩,hu,le_rfl⟩
  obtain ⟨⟨t,u⟩,hy,hm⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn ⟨z,hz'⟩
    (f := r.err) (fun y hy => (hz y hy).1.continuousWithinAt)
  obtain ⟨_,hj,hp',hb,ht'⟩ := hz _ hy
  obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := hy
  change 0 ≤ t at h₁
  change 1 ≤ u at h₃
  by_contra hn
  have hpz : 0 < r.err z := by
    rcases ht.eq_or_lt with ht|ht
    · obtain ⟨t,u⟩ := z
      change 0 = t at ht
      subst t
      exact (hn (r.base _ _)).elim
    exact div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hn)) ht
  have hmax : 0 < r.err (t,u) := hpz.trans_le (hm hz')
  have ht0 : 0 < t := h₁.lt_of_ne (by rintro rfl;simp [err,squared] at hmax)
  have hu0 := one_pos.trans_le h₃
  have hd := r.backward hp' hu0 ht0 ht' hj
  have ha := (Chords.signs_of_deriv_pos hd (mul_pos hmax
    (sub_pos.mpr ((one_lt_div (mul_pos hp' hu0)).mpr hb)))).2
  obtain ⟨q,hq,hk,hj⟩ := (ha.and (permitted_step ht0 h₃)).exists
  simp only [zero_mul,add_zero] at hq
  exact hq.not_ge (hm ⟨Icc_subset_Icc le_rfl h₂ hk,Icc_subset_Icc le_rfl h₄ hj⟩)

end Retraction
end CrossZero.UpperArc.Double
