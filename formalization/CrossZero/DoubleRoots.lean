module

public import CrossZero.DoubleTails

@[expose] public section

/-! On the central locus the left entry is unobstructed. On the
right an entry strictly above one at the limiting field stays above
all possible horizontal roots for sufficiently small parameters. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Double
open Horizontal Fiber Equator Pole
open Saddle hiding ref tip
variable {a c l u s t v β κ : ℝ} {p : Settings} {z : Plane} {x : Family}

variable {K : Set BasePoint} {b : Chart K (8+1)}
  {N : ℕ} {w : Weight b (N+1)} {U V m r e : ℝ} {g : Sector c κ} {d : g.Timing}
open Real
variable {f : Leg w c v 2}
open Center
namespace Patch
variable (h : Patch d b v e) (f) {y : Slice}

lemma plain (b : Chart K (8+1)) (hc : 0 < c) (hm : 0 < p.m) (hl : 0 < l)
    (hd : p.δ = 0) (hb : p.b ≤ 0) (hg : 0 < p.g) :
    allowed b c p (p.m*l) 1 := by
  intro u hu
  have hp := (mul_pos hm hl).trans_le hu.1
  have he := pi_factor b.A c (ray_physical p u) (add_pos hm hp).ne'
  change b.pi (c,Horizontal.ray p u) =
    c^2*(u^2-p.b*u+p.g+c*p.δ*u^2*(p.m+u)*piFactor b.A (c,Horizontal.ray p u)) at he
  rw [Chart.heightSpeed,he,hd,mul_zero,zero_mul,zero_mul,zero_mul,add_zero]
  exact mul_pos hp (mul_pos (pow_pos hc _) (add_pos_of_nonneg_of_pos
    (sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg hb hp.le).trans (sq_nonneg _))) hg))

lemma above (b : Chart K (8+1)) (hc : 0 < c) (hm : 0 < p.m) (hl : 0 < l)
    (hd : p.δ = 0) (hb : 0 < 2*(p.m*l)-p.b)
    (hg : 0 < (p.m*l)^2-p.b*(p.m*l)+p.g) : allowed b c p (p.m*l) 1 := by
  intro u hu
  have hp := (mul_pos hm hl).trans_le hu.1
  have he := pi_factor b.A c (ray_physical p u) (add_pos hm hp).ne'
  change b.pi (c,Horizontal.ray p u) =
    c^2*(u^2-p.b*u+p.g+c*p.δ*u^2*(p.m+u)*piFactor b.A (c,Horizontal.ray p u)) at he
  rw [Chart.heightSpeed,he,hd,mul_zero,zero_mul,zero_mul,zero_mul,add_zero]
  exact mul_pos hp (mul_pos (pow_pos hc _) (by nlinarith [mul_nonneg (sub_nonneg.mpr hu.1) hb.le,sq_nonneg (u-p.m*l)]))

def bench (c : ℝ) (y : Slice) := normal c y.1 y.2 0 0 0
lemma bench_t (c e : ℝ) : Tendsto (bench c) (𝓝 (centerPt e)) (𝓝 (profile 2 1 0 0)) := by
  have hc : ContinuousAt (bench c) (centerPt e) :=
    ((normal_c c 1 e 2 0 0 0 1).continuousAt.comp (x := centerPt e)
      (f := fun x : Slice => (((x,0),0),0)) (by fun_prop)).snd.fst
  have hh : bench c (centerPt e) = profile 2 1 0 0 := by
    rw [bench,centerPt,normal0];rfl
  rw [← hh];exact hc

lemma axis_stretch (c : ℝ) (y : Slice) :
    (Center.axis c y).1 = (bench c y).stretch y.1.1.1 := by
  have he : Center.axis c y = zoom (normalized c y.1 y.2 0 0 0) := by
    simp [Center.axis,raw_eq]
  exact congrArg Prod.fst he

lemma unobstructed (hr : Station w c v (-2) 1) :
    ∀ᶠ y in 𝓝 (centerPt e), h.live (Center.axis c y) → 0 < h.leftTail f (Center.axis c y) := by
  have ht := bench_t c e
  filter_upwards [(axis_to c e).eventually (h.gates f hr),
    ht.snd_nhds.fst_nhds.snd_nhds.eventually (gt_mem_nhds (a := (0:ℝ)) (by norm_num [Center.profile])),
    ht.snd_nhds.snd_nhds.fst_nhds.eventually (lt_mem_nhds (a := (0:ℝ)) (by norm_num [Center.profile]))]
    with y hx hb hg hy
  have he := (hx hy).1.left
  have hm : 0 < y.1.1.1 := hy.1
  apply he.positive.mp
  refine he.domain.mpr (plain b he.scale he.ratio he.sign rfl ?_ ?_)
  · rw [axis_stretch]
    exact mul_nonpos_of_nonneg_of_nonpos hm.le hb.le
  · rw [axis_stretch]
    exact mul_pos (pow_pos hm 2) hg

lemma clear_above (hl : 1 < l) :
    ∀ᶠ x : Slice × ℝ in 𝓝 (centerPt e,l), 0 < x.1.1.1.1 →
    let p := (Center.axis c x.1).1.flip
    0 < 2*(p.m*x.2)-p.b ∧ 0 < (p.m*x.2)^2-p.b*(p.m*x.2)+p.g := by
  have ht := (bench_t c e).comp
    (show Tendsto (@Prod.fst Slice ℝ) (𝓝 (centerPt e,l)) (𝓝 (centerPt e)) from continuousAt_fst)
  have hb := ht.snd_nhds.fst_nhds.snd_nhds
  have hg := ht.snd_nhds.snd_nhds.fst_nhds
  have hs : Tendsto (@Prod.snd Slice ℝ) (𝓝 (centerPt e,l)) (𝓝 l) := continuousAt_snd
  have h₁ : 0 < 2*l+(profile 2 1 0 0).b := by
    change (0:ℝ) < 2*l+(0-2);linarith
  have h₂ : 0 < l^2+(profile 2 1 0 0).b*l+(profile 2 1 0 0).g := by
    change (0:ℝ) < l^2+(0-2)*l+(0+1)
    nlinarith [sq_pos_of_pos (sub_pos.mpr hl)]
  filter_upwards [((hs.const_mul 2).add hb).eventually (lt_mem_nhds h₁),
    (((hs.pow 2).add (hb.mul hs)).add hg).eventually (lt_mem_nhds h₂)]
    with x hx he hm
  rw [axis_stretch]
  simp only [Settings.flip_m,Settings.flip_b,Settings.flip_g,Settings.stretch,
    show (bench c x.1).m = 1 from rfl,mul_one,sub_neg_eq_add]
  constructor
  · convert mul_pos hm hx using 1
    dsimp [Function.comp_def,Settings.m,Settings.b];ring
  · convert mul_pos (pow_pos hm 2) he using 1
    dsimp [Function.comp_def,Settings.m,Settings.b,Settings.g];ring

end Patch
end CrossZero.UpperArc.Double
