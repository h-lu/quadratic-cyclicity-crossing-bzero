module

public import CrossZero.DoubleNumerator

@[expose] public section

/-! Smooth numerator at zero dilation and exact face formula
on the part of the limiting family with vanishing incoming tag. -/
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
namespace Patch
variable (h : Patch d b v e) (f) {z : Zoom}

lemma left_c (hd : p.δ = 0) (hk : p.k = 1) (ha : p.a = 2) :
    ContDiffAt ℝ 8 (h.left f) (0,p,e) := by
  have ht := h.L_c f
  rw [← focus0 hd hk ha] at ht
  have ho := f.station.exit
  have hn := f.station.norm
  rw [← hk,← ha] at ho hn
  have hf := w.reduced_c (Nat.succ_pos _) hd ho hn (y := 0) le_rfl
    (V := fixedV v) f.station.level contDiffAt_const
  have he : h.L f (focus (0,p,e)) = 0 := by rw [focus0 hd hk ha,L,h.clock0];exact UnitAt.zero _ _
  have hf' : ContDiffAt ℝ 8 (w.reduced c (fixedV v)) (0,p,h.L f (focus (0,p,e))) := by
    rw [he];exact hf
  exact hf'.comp ((0:ℝ),p,e) (f := fun z : Zoom => (z.1,z.2.1,h.L f (focus z)))
    (contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk ((ht.of_le (by norm_num)).comp _
      (f := focus) focus_c.contDiffAt)))

lemma right_c (hr : Station w c v (-2) 1) (hd : p.δ = 0) (hk : p.k = 1) (ha : p.a = 2) :
    ContDiffAt ℝ 8 (fun z => h.right z w) (0,p,e) := by
  have ht := h.rc
  rw [← focus0 hd hk ha] at ht
  have ho := hr.exit
  have hn := hr.norm
  have hk' : p.flip.k = 1 := hk
  have ha' : p.flip.a = -2 := by simp [ha]
  have hd' : p.flip.δ = 0 := by simp [hd]
  rw [← hk',← ha'] at ho hn
  have hf := w.reduced_c (Nat.succ_pos _) hd' ho hn h.label
    (V := fixedV v) hr.level contDiffAt_const
  rw [← focus0 hd hk ha] at hf
  exact hf.comp ((0:ℝ),p,e) (f := fun z : Zoom => (z.1,z.2.1.flip,h.R (focus z)))
    (contDiffAt_fst.prodMk ((revZ_c.contDiffAt.snd.fst).prodMk ((ht.of_le (by norm_num)).comp _
      (f := focus) focus_c.contDiffAt)))

lemma numerator_c (hr : Station w c v (-2) 1) (hd : p.δ = 0) (hk : p.k = 1) (ha : p.a = 2) :
    ContDiffAt ℝ 8 (h.numerator f) (0,p,e) := by
  have hl := h.left_c f hd hk ha
  have hg := h.right_c hr hd hk ha
  have hj := h.jc
  have hv := h.hc
  have hu := h.rate_c f
  have hm := h.change_c f
  rw [← focus0 hd hk ha] at hj hv hu hm
  have ht := (focus_c (n := 8)).contDiffAt (x := ((0:ℝ),p,e))
  exact ((((hj.of_le (by norm_num)).comp _ (f := focus) ht).mul hl).sub
    (((hu.of_le (by norm_num)).comp _ (f := focus) ht).mul hg)).add
      ((((scaleD_c c).contDiffAt.mul hg).mul hl).mul ((hv.comp _ (f := focus) ht).sub
        (hm.comp _ (f := focus) ht)))

lemma numerator_face (hd : p.δ = 0) (hk : p.k = 1) (ha : p.a = 2)
    (ht : h.tag (hub t) = 0) :
    h.numerator f (0,p,t) = h.J (hub t)*p.g -
      ((p.m*h.R (hub t))^2+p.b*(p.m*h.R (hub t))+p.g) := by
  simp only [numerator,sectionN,left,right,focus0 hd hk ha,
    w.reduced_zero (Nat.succ_pos _),leading,L,rate,clock,ht,scaleD,
    UnitAt.zero,UnitAt.rate_zero,Settings.flip_g,Settings.flip_m,Settings.flip_b]
  ring

end Patch
end CrossZero.UpperArc.Double
