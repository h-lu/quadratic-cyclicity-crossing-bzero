module

public import CrossZero.DoubleAttenuation
public import CrossZero.ScalarMaximum

@[expose] public section

/-! After a zero of the angular speed the extension vanishes.
Consequently positive weights detect exactly the traversable domain. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Double
open Horizontal Fiber Equator Pole
open Saddle hiding ref tip
variable {a c l u s t v τ β w κ : ℝ} {p : Settings} {z : Plane} {x : Family}

def Allowed (c κ : ℝ) (p : Settings) (w : ℝ) :=
  ∀ x ∈ Icc (low κ) w, 0 < D c p x

lemma Allowed.mono (h : Allowed c κ p w) (hu : u ≤ w) : Allowed c κ p u :=
  fun _ hx => h _ (Icc_subset_Icc_right hu hx)

lemma Allowed.pos (h : Allowed c κ p w) (hw : low κ ≤ w) : 0 < D c p w :=
  h _ (right_mem_Icc.mpr hw)

structure Good (c κ : ℝ) (p : Settings) (B : Family → ℝ) : Prop where
  kp : 0 < κ
  lp : 0 < low κ
  clear : Allowed c κ p (start κ)
  exit : 0 < D c p (high κ)
  ode : ∀ w ∈ Icc (start κ) (high κ), ∃ d,
    HasDerivAt (fun t => B (p,t)) d w ∧ D c p w*d = -B (p,w)
  positive : ∀ w ∈ Icc (start κ) (high κ), Allowed c κ p w → 0 < B (p,w)

namespace Good
variable {B : Family → ℝ} (h : Good c κ p B)
include h

lemma low_lt : low κ < start κ := by unfold low start;linarith [h.kp]

lemma stop (hw : w ∈ Icc (start κ) (high κ)) (hn : ¬Allowed c κ p w) :
    B (p,w) = 0 := by
  unfold Allowed at hn
  push Not at hn
  obtain ⟨r,hr,he⟩ := hn
  have hrs : start κ < r := lt_of_not_ge fun hh => he.not_gt (h.clear r ⟨hr.1,hh⟩)
  have hc : ContinuousOn (D c p) (Icc (start κ) r) :=
    fun x hx => (D_cont c p x (h.lp.trans_le (h.low_lt.le.trans hx.1))).continuousWithinAt
  obtain ⟨q,hq,hz⟩ := intermediate_value_Icc' hrs.le hc
    (show (0:ℝ) ∈ Icc (D c p r) (D c p (start κ)) from ⟨he,(h.clear.pos h.low_lt.le).le⟩)
  have hqw := hq.2.trans hr.2
  have hq' : q < high κ := (hqw.trans hw.2).lt_of_ne (by
    rintro rfl;exact h.exit.ne' hz)
  let W (t : ℝ) := B (p,q+t)
  have hd (t) (ht : t ∈ Icc 0 (high κ-q)) : ∃ d, HasDerivAt W d t ∧
      -D c p (q+t)*d = W t := by
    obtain ⟨d,hd,he⟩ := h.ode (q+t) ⟨by linarith [ht.1,hq.1],by linarith [ht.2]⟩
    have hg := hd.comp t ((hasDerivAt_id' t).const_add q)
    exact ⟨d,hg.congr_deriv (mul_one _),by rw [neg_mul,he,neg_neg]⟩
  obtain ⟨d,_,he⟩ := hd 0 (left_mem_Icc.mpr (sub_nonneg.mpr hq'.le))
  rw [add_zero,hz,neg_zero,zero_mul] at he
  have hh := vanishing_max (S := fun t => -D c p (q+t)) (H := fun _ => 1)
    (sub_pos.mpr hq') (f := W) (fun t ht => (hd _ ht).choose_spec.1.continuousAt.continuousWithinAt)
    he.symm (by rw [add_sub_cancel];exact neg_nonpos.mpr h.exit.le)
    (fun t ht => ⟨one_pos,by simpa only [one_mul] using hd t (Ioc_subset_Icc_self ht)⟩)
  simpa only [W,add_sub_cancel] using hh (w-q) ⟨sub_nonneg.mpr hqw,sub_le_sub_right hw.2 q⟩

lemma iff_pos (hw : w ∈ Icc (start κ) (high κ)) : 0 < B (p,w) ↔ Allowed c κ p w :=
  ⟨fun hp => by_contra fun hn => hp.ne' (h.stop hw hn),h.positive _ hw⟩

lemma nonneg (hw : w ∈ Icc (start κ) (high κ)) : 0 ≤ B (p,w) := by
  by_cases hd : Allowed c κ p w
  · exact (h.positive w hw hd).le
  exact (h.stop hw hd).ge

lemma slope (hw : w ∈ Icc (start κ) (high κ)) (hd : Allowed c κ p w) :
    HasDerivAt (fun t => B (p,t)) (-B (p,w)/D c p w) w := by
  obtain ⟨d,h₁,h₂⟩ := h.ode _ hw
  exact h₁.congr_deriv ((eq_div_iff (hd.pos (h.low_lt.le.trans hw.1)).ne').mpr
    (by rw [mul_comm,h₂]))

lemma falling (hw : w ∈ Icc (start κ) (high κ)) (hd : Allowed c κ p w) :
    StrictAntiOn (fun t => B (p,t)) (Icc (start κ) w) := by
  have h₁ (t) (ht : t ∈ Icc (start κ) w) :=
    h.slope (Icc_subset_Icc_right hw.2 ht) (hd.mono ht.2)
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun t ht => (h₁ _ ht).continuousAt.continuousWithinAt) ?_
  intro t ht
  have ht' := interior_subset ht
  rw [(h₁ t ht').deriv]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos
    (h.positive _ (Icc_subset_Icc_right hw.2 ht') (hd.mono ht'.2)))
    (hd _ ⟨h.low_lt.le.trans ht'.1,ht'.2⟩)

end Good
end CrossZero.UpperArc.Double
