module

public import CrossZero.CuspClosed

@[expose] public section

/-! For the zero-B reference family the normalized horizontal
coefficient β is b/h. Its sign is opposite to the coefficient in
the left limiting quadratic in the article. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Cusp.Anchor
open Horizontal UpperArc UpperArc.Peak
open Transition (uL uR L_pos R_pos μ)
variable {β γ h s t l u δ ε M : ℝ} {p : Settings} {z : Zoom}
  {ι : Type*} {F : Filter ι} {Z : ι → Zoom} {T H B D : ι → ℝ}

def face (β : ℝ) := bounded 1 (-1) β 0
def domain := Ioo (-uR) uL
def difference (β : ℝ) :=
  ordinaryValue ((face β).flip,uR)-ordinaryValue (face β,uL)

lemma ordinary_zero (hg : p.g = 0) (hy : 0 < t) (hb : p.b < t) : Ordinary p t := by
  refine (ordinary_iff _ _).mpr ⟨hy,fun y he => ?_⟩
  rw [quadratic,hg,add_zero,sq,← sub_mul]
  exact mul_pos (sub_pos.mpr (hb.trans_le he)) (hy.trans_le he)

lemma regular_left (hb : β < uL) : Ordinary (face β) uL := ordinary_zero rfl L_pos hb

lemma regular_right (hb : -uR < β) : Ordinary (face β).flip uR :=
  ordinary_zero rfl R_pos (neg_lt.mp hb)

lemma integral_mono {q : Settings} (hp : Ordinary p t) (hq : Ordinary q t)
    (he : p.g = q.g) (hb : p.b < q.b) :
    ordinaryValue (p,t) < ordinaryValue (q,t) := by
  have hd (r : ℝ) (hr : r ∈ Icc 0 (1/t)) :=
    (deriv_initial hr.1 (p := q) (fun y hy => hq.2 y ⟨hy.1,hy.2.trans hr.2⟩)).sub
      (deriv_initial hr.1 (p := p) (fun y hy => hp.2 y ⟨hy.1,hy.2.trans hr.2⟩))
  have hm : StrictMonoOn (fun y => initial q y-initial p y) (Icc 0 (1/t)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun r hr => (hd r hr).continuousAt.continuousWithinAt)
    intro r hr
    have hi := interior_subset hr
    rw [interior_Icc] at hr
    rw [(hd r hi).deriv,sub_pos]
    apply div_lt_div_of_pos_left hr.1 (hq.2 r hi)
    simp only [dual,he]
    exact add_lt_add_left (sub_lt_sub_left (mul_lt_mul_of_pos_right hb hr.1) _) _
  have ht := one_div_pos.mpr hp.1
  have hh := hm (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le) ht
  simpa only [ordinaryValue,initial,intervalIntegral.integral_same,sub_self,sub_pos] using hh

lemma decreasing : StrictAntiOn difference domain := by
  intro β hβ γ hγ h
  exact sub_lt_sub (integral_mono (regular_right hγ.1) (regular_right hβ.1) rfl
    (neg_lt_neg h)) (integral_mono (regular_left hβ.2) (regular_left hγ.2) rfl h)

lemma upper_point : -μ ∈ domain ∧ difference (-μ) < 0 :=
  ⟨⟨neg_lt_neg Transition.R_large,(neg_neg_of_pos Transition.μ_pos).trans L_pos⟩,
    sub_neg.mpr Transition.action_gap⟩

end CrossZero.Cusp.Anchor
