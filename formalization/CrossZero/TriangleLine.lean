module

public import CrossZero.LinePassage

@[expose] public section

/-! An exact scaled invariant line at nonzero scale. Here β=b/h and
τ=v_k/h². The latter remains regular when k passes through zero. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc
open Horizontal Fiber
variable {p : Settings} {c k l y τ β a : ℝ} {z : Plane} {K : Set BasePoint} {n : ℕ}

structure Triangle (c : ℝ) (p : Settings) (τ β l : ℝ) : Prop where
  scale : 0 < p.m
  sign : 0 < l
  drift : p.δ = 0
  high : p.k = τ*(1+(c*p.m)^2*τ)
  trace : p.a = -β*(1+(c*p.m)^2*τ)
  low : p.b = p.m*β
  corner : p.g*(1+2*(c*p.m)^2*τ) = p.m^2*τ
  root : l^2-β*l+p.g/p.m^2 = 0

def barrier (τ l : ℝ) (z : Plane) := 1+τ*z.2+l*z.1
def cofactor (c : ℝ) (p : Settings) (τ l : ℝ) (z : Plane) :=
  l*((c*p.m)^2-(1+(c*p.m)^2*τ)*z.2)+c^2*p.g*z.1

lemma barrier_zero (hl : 0 < l) : barrier τ l z = 0 ↔ z = line τ l z.2 := by
  simp only [barrier,line,base,Prod.ext_iff,and_true,eq_div_iff hl.ne']
  constructor <;> intro h <;> linarith

namespace Triangle
variable (h : Triangle c p τ β l)
include h

lemma poly : p.g = p.m^2*(β*l-l^2) := by
  have hm := h.scale
  have hh := h.root
  field_simp at hh
  linarith

lemma rate (z : Plane) : τ*(scaled c p z).2+l*(scaled c p z).1 =
    cofactor c p τ l z * barrier τ l z := by
  simp only [scaled,cofactor,barrier,h.drift,h.high,h.trace,h.low]
  apply mul_left_cancel₀ (pow_ne_zero 2 h.scale.ne')
  linear_combination -p.m^2*c^2*z.1*h.poly + z.1*z.2*((1+(c*p.m)^2*τ)*h.poly-h.corner)

lemma jet (z : Plane) :
    Jet (barrier τ l) z (scaled c p z) (cofactor c p τ l z*barrier τ l z) := by
  have hi := Jet.identity z (scaled c p z)
  exact (((Jet.const _ _ 1).add (hi.snd.scalar τ)).add (hi.fst.scalar l)).change
    (by rw [zero_add,h.rate])

lemma tangent (y : ℝ) :
    scaled c p (line τ l y) = ((line τ l y).1*y) • ((-τ/l,1) : Plane) := by
  have he := h.rate (line τ l y)
  rw [(barrier_zero h.sign).mpr rfl,mul_zero] at he
  have hv : (scaled c p (line τ l y)).2 = (line τ l y).1*y := by simp [scaled,h.drift,line]
  refine Prod.ext ?_ (by simpa using hv)
  rw [Prod.smul_fst,smul_eq_mul,← hv,← mul_div_assoc,eq_div_iff h.sign.ne']
  linarith

end Triangle

lemma radial_rigidity {r : ℝ} {F : ℝ → ℝ} (hr : 0 ≤ r) (h0 : F 0 = 0)
    (hc : ContinuousOn F (Icc 0 r))
    (hd : ∀ t ∈ Ioo 0 r, ∃ D : ℝ, HasDerivAt F D t ∧ D*F t ≤ 0) :
    F r = 0 := by
  rcases hr.eq_or_lt with e|e
  · rwa [← e]
  have hs : ∀ t ∈ Ioo 0 r, HasDerivAt (fun u => F u^2) (2*deriv F t*F t) t ∧
      2*deriv F t*F t ≤ 0 := by
    intro t ht
    obtain ⟨v,hv,hv'⟩ := hd t ht
    rw [hv.deriv]
    exact ⟨(hv.pow 2).congr_deriv (by norm_num;ring),by linarith⟩
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (fun u => F u^2)
    (fun t => 2*deriv F t*F t) e (hc.pow 2) (fun t h => (hs t h).1)
  have hn := (he ▸ (hs t ht).2 : (F r^2-F 0^2)/(r-0) ≤ 0)
  rw [h0,zero_pow (by decide : 2 ≠ 0),_root_.sub_zero,_root_.sub_zero,
    div_le_iff₀ e,zero_mul] at hn
  nlinarith

end CrossZero.UpperArc
