module

public import CrossZero.CuspBalance

@[expose] public section

/-! The displacement extends across the stop, and its first
variation along the mass-zero face comes just from the exit floors. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Cusp
open Horizontal
variable {K : Set BasePoint} {n N : ℕ} {b : Chart K (n+1)} {W : Weight b (N+1)}
  {p : Settings} {x : BasePoint} {c a k θ l r u v y : ℝ}
open UpperArc
variable {z : Zoom}
variable {ι : Type*} {F : Filter ι} {Z : ι → Zoom} {T : ι → ℝ} {Y R U : Foot → ℝ}

def closing (W : Weight b (N+1)) (c v : ℝ) (Y R : Foot → ℝ) (x : Foot) :=
  passDelta W c v x.1 (Y x) (R (UpperArc.swap x))

def offset (d : Foot) (x : Foot) (t : ℝ) := x+t • d

lemma offset_law (d x : Foot) : HasDerivAt (offset d x) d 0 :=
  (((hasDerivAt_id' (0:ℝ)).smul_const d).const_add x).congr_deriv (one_smul _ _)

@[simp] lemma offset_zero (d x : Foot) : offset d x 0 = x := by simp [offset]

lemma offset_lim (d x : Foot) : Tendsto (offset d x) (𝓝 0) (𝓝 x) := by
  simpa only [offset_zero] using (offset_law d x).continuousAt.tendsto

def floorSum (b : Chart K (n+1)) (c : ℝ) (x : Foot) :=
  b.floorFactor c x.1 + b.floorFactor c x.1.flip

structure Joined (W : Weight b (N+1)) (c v a k : ℝ) (Y R : Foot → ℝ) : Prop where
  left : Station W c v a k
  right : Station W c v (-a) k
  L : ContDiffAt ℝ 1 Y (atLimit a k,0)
  R' : ContDiffAt ℝ 1 R (atLimit (-a) k,0)
  L₀ : 0 ≤ Y (atLimit a k,0)
  R₀ : 0 ≤ R (atLimit (-a) k,0)

namespace Joined
variable (h : Joined W c v a k Y R)
include h

lemma smooth : ContDiffAt ℝ 1 (closing W c v Y R) (atLimit a k,0) := by
  have hl := W.tail_c (Nat.succ_pos _) h.left.exit h.left.norm h.L₀
    (V := fixedV v) contDiffAt_const
  have hr := W.tail_c (Nat.succ_pos _) h.right.exit h.right.norm h.R₀
    (V := fixedV v) contDiffAt_const
  have h₁ := h.left.exit.floor_c.comp (atLimit a k,(0:ℝ)) (f := Prod.fst) contDiffAt_fst
  have h₂ := h.right.exit.floor_c.comp (atLimit (-a) k,(0:ℝ)) (f := Prod.fst) contDiffAt_fst
  have ha := (hl.of_le (by norm_cast;omega : (1:ℕ∞ω) ≤ ↑(n+2:ℕ))).comp (atLimit a k,(0:ℝ))
    (f := fun x : Foot => (x.1,Y x)) (contDiffAt_fst.prodMk h.L)
  have hb := (hr.of_le (by norm_cast;omega : (1:ℕ∞ω) ≤ ↑(n+2:ℕ))).comp (atLimit (-a) k,(0:ℝ))
    (f := fun x : Foot => (x.1,R x)) (contDiffAt_fst.prodMk h.R')
  rw [← swap_limit] at h₂ hb
  have hd := (h₁.sub (h₂.comp _ (f := UpperArc.swap) swap_c.contDiffAt)).of_le
    (by norm_cast;omega : (1:ℕ∞ω) ≤ ↑(n+2:ℕ))
  exact hd.add (ha.sub (hb.comp _ (f := UpperArc.swap) swap_c.contDiffAt))

lemma floors : ContinuousAt (floorSum b c) (atLimit a k,0) ∧
    0 < floorSum b c (atLimit a k,0) := by
  have he : (atLimit a k).flip = atLimit (-a) k := congrArg Prod.fst (swap_limit a k 0)
  have hc := (h.right.exit.factor_c (Nat.succ_pos _)).continuousAt
  rw [← he] at hc
  constructor
  · have ht : ContinuousAt (fun x : Foot => x.1.flip) (atLimit a k,0) :=
      ((Settings.flip_c (n := 1)).continuous.continuousAt.comp continuousAt_fst)
    have hl := ((h.left.exit.factor_c (Nat.succ_pos _)).continuousAt.comp
      (x := (atLimit a k,(0:ℝ))) (f := Prod.fst) continuousAt_fst)
    exact hl.add (hc.comp (x := (atLimit a k,(0:ℝ))) (f := fun x : Foot => x.1.flip) ht)
  · change 0 < b.floorFactor c (atLimit a k)+b.floorFactor c (atLimit a k).flip
    rw [he]
    exact add_pos (h.left.exit.factor_pos (Nat.succ_pos _))
      (h.right.exit.factor_pos (Nat.succ_pos _))

lemma face : ∀ᶠ x in 𝓝 (atLimit a k,(0:ℝ)), x.1.m = 0 →
    closing W c v Y R x = x.1.δ*floorSum b c x := by
  have ht := (swap_c (r := 1)).continuous.tendsto (atLimit a k,0)
  rw [swap_limit] at ht
  filter_upwards [continuousAt_fst.eventually h.left.exit.floor_split,
    ht.eventually (continuousAt_fst.eventually h.right.exit.floor_split)] with x hx hy hm
  change b.floor c x.1.flip = x.1.flip.δ*b.floorFactor c x.1.flip at hy
  rw [closing,passDelta,hx,hy,W.split,W.split,floorSum]
  simp only [Settings.flip_m,Settings.flip_δ,hm,zero_mul,pow_succ]
  ring

lemma derivative {d : Foot} (hd : d.1.m = 0) :
    fderiv ℝ (closing W c v Y R) (atLimit a k,0) d =
      d.1.δ * floorSum b c (atLimit a k,0) := by
  let x : Foot := (atLimit a k,0)
  have hh := (h.smooth.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (offset_law d x) (offset_zero d x).symm
  apply hh.unique
  have he : (fun t => closing W c v Y R (offset d x t)) =ᶠ[𝓝 0]
      fun t => t*(d.1.δ*floorSum b c (offset d x t)) := by
    filter_upwards [(offset_lim d x).eventually h.face] with t ht
    rw [ht (show (offset d x t).1.m = 0 by
        change (atLimit a k).m+t*d.1.m = 0
        simp [hd])]
    change ((atLimit a k).δ+t*d.1.δ)*_ = _
    rw [show (atLimit a k).δ = 0 from rfl,zero_add,mul_assoc]
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have ht := tendsto_const_nhds (x := d.1.δ) |>.mul
    ((h.floors.1.tendsto.comp (offset_lim d x)).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ)))
  refine ht.congr' ?_
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht' hn
  have h₀ := he.self_of_nhds
  change _ = t⁻¹ • (_ - _)
  simp only [Function.comp_apply,zero_add,ht',h₀,zero_mul,_root_.sub_zero,smul_eq_mul,
    inv_mul_cancel_left₀ (show t ≠ 0 from hn)]

end Joined
end CrossZero.Cusp
