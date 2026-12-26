module

public import CrossZero.TheoremOne

@[expose] public section

/-! Exact path of Theorem 3 and elementary bounds for the
limiting roots of the upper saddle. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Transition
open Horizontal UpperArc
variable {a b c h r v t y u g δ s β ε γ ξ θ Q : ℝ} {p : Settings}

def μ : ℝ := 11/10
def uL := Peak.pos (-1)
def uR := Peak.pos 1

def params (h g δ : ℝ) : Params := (h^2*g,-h^2,h,-μ*h,δ)
def data (g δ : ℝ) : Settings := ((1,1),(-1,-μ),(g,δ))
def leftP (g : ℝ) : Settings := data g 0
def rightP (g : ℝ) : Settings := (leftP g).flip

lemma fixed (h g δ : ℝ) :
    (params h g δ).field-X_B (h^2*g) = (params h 0 δ).field-X_B 0 := by
  have hh := Y_sub_base (h^2*g) (-h^2) h (-μ*h) δ
  simpa only [params,Params.field,Params.B,Params.k,Params.α,Params.b,Params.δ,mul_zero] using hh

lemma μ_pos : 0 < μ := by norm_num [μ]
lemma root_mul : uR*uL = 1 := Peak.mul_eq 1
lemma root_diff : uR-uL = 1 := Peak.gap_eq 1
lemma L_pos : 0 < uL := Peak.pos_pos _
lemma R_pos : 0 < uR := Peak.pos_pos _
lemma L_inv : 1/uL = uR := (div_eq_iff L_pos.ne').mpr root_mul.symm
lemma R_inv : 1/uR = uL := (div_eq_iff R_pos.ne').mpr ((mul_comm ..).trans root_mul).symm

lemma L_bounds : 61/100 < uL ∧ uL < 62/100 := by
  have he : uL^2 = 1 + (-1)*uL := Peak.pos_eq (-1)
  constructor
  · by_contra! h
    nlinarith [mul_nonneg L_pos.le (sub_nonneg.mpr h)]
  by_contra! h
  nlinarith [mul_nonneg L_pos.le (sub_nonneg.mpr h)]

lemma R_large : μ < uR := by unfold μ;linarith [L_bounds.1,root_diff]

lemma left_ord : Ordinary (leftP 0) uL := by
  refine (ordinary_iff _ _).mpr ⟨L_pos,fun t ht => ?_⟩
  have hh := L_pos.trans_le ht
  change 0 < t^2- -μ*t+0
  rw [neg_mul,sub_neg_eq_add]
  have := μ_pos
  positivity
lemma right_ord : Ordinary (rightP 0) uR := by
  refine (ordinary_iff _ _).mpr ⟨R_pos,fun t ht => ?_⟩
  change 0 < t^2- - -μ*t+0
  rw [neg_neg,add_zero,sq,← sub_mul]
  exact mul_pos (sub_pos.mpr (R_large.trans_le ht)) (R_pos.trans_le ht)

end CrossZero.Transition
