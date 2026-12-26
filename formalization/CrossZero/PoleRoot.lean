module

public import CrossZero.PoleField

@[expose] public section

/-! At a simple angular root the larger reciprocal l is strictly
greater than 1. Its radial saddle exponent is l²−1. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Pole
open Horizontal Fiber Equator
open Saddle hiding ref
variable {a c l u s t v τ β : ℝ} {p : Settings} {z : Plane} {x : Family}

structure Large (a l : ℝ) : Prop extends Ray a 1 l where
  big : 1 < l

theorem large (ha : a < -2) : ∃ l, Large a l := by
  have hd : 0 < a^2-4 := by nlinarith
  have he := Real.sq_sqrt hd.le
  let l := (-a+Real.sqrt (a^2-4))/2
  have hl : 1 < l := by unfold l;linarith [Real.sqrt_pos.mpr hd]
  refine ⟨l,⟨zero_lt_one.trans hl,?_⟩,hl⟩
  unfold cubic l
  linear_combination he/4

lemma clear_below (hr : Ray a 1 l) (hl : 1 ≤ l) (hu : 0 ≤ u) (hs : u < 1/l) :
    Clear a 1 u := by
  have he := hr.root
  unfold cubic at he
  have hp := hr.pos
  refine ⟨hu,fun t ht => ?_⟩
  have h₁ := (lt_div_iff₀ hp).mp (ht.2.trans_lt hs)
  have h₂ := mul_le_mul_of_nonneg_left hl ht.1
  have h₃ : 0 < (1-t*l)*(l-t) := mul_pos (by linarith) (by linarith)
  apply pos_of_mul_pos_left _ hp.le
  unfold D
  linarith [congrArg (t*·) he]

namespace Large
variable (h : Large a l)
include h

lemma gap : 0 < 2*l+a := by
  have he := h.root
  unfold cubic at he
  apply pos_of_mul_pos_left _ h.pos.le
  nlinarith [h.big]

lemma exponent : 0 < l^2-1 := by nlinarith [h.big]

lemma zero : 1+a*(1/l)+(1/l)^2 = 0 := by
  have hp := h.pos
  have he := h.root
  unfold cubic at he
  field_simp
  linarith

lemma tilt : a+2*(1/l) = -(l^2-1)*(1/l) := by
  have hp := h.pos
  have he := h.root
  unfold cubic at he
  field_simp
  linarith

end Large

structure Root (c a l : ℝ) where
  ray : Large a l
  E : Settings → ℝ
  smooth : ContDiffAt ℝ 16 E (ref a)
  base : E (ref a) = 1/l
  zero : ∀ᶠ p in 𝓝 (ref a), edge c p (E p) = 0
  unique : ∀ᶠ x in 𝓝 (ref a,1/l), edge c x.1 x.2 = 0 ↔ E x.1 = x.2

theorem root (c : ℝ) (h : Large a l) : Nonempty (Root c a l) := by
  let F (x : Family) := edge c x.1 x.2
  have hc : ContDiffAt ℝ 16 F (ref a,1/l) := by
    have hs := (slope_c c a 16).comp (ref a,1/l) (f := @Prod.fst Settings ℝ) contDiffAt_fst
    unfold F edge H Peak.B Settings.m Settings.a Settings.g
    fun_prop
  have hd : HasDerivAt (fun t => F (ref a,t)) (a+2*(1/l)) (1/l) := by
    simp only [F,edge_ref]
    have hi := hasDerivAt_id' (1/l)
    exact (((hi.const_mul a).const_add 1).add (hi.pow 2)).congr_deriv (by norm_num)
  have hn : a+2*(1/l) < 0 := h.tilt.trans_lt
    (mul_neg_of_neg_of_pos (neg_neg_of_pos h.exponent) (one_div_pos.mpr h.pos))
  obtain ⟨E,hE,hs,hz,he⟩ := implicit_finite (n := 16) (by decide) hc
    (by simp only [F,edge_ref,h.zero]) hd hn.ne
  exact ⟨⟨h,E,hs,hE,hz,he⟩⟩

end CrossZero.UpperArc.Pole
