module

public import CrossZero.UpperComparison

@[expose] public section

/-! Both slow scales in one set of coordinates. For upper arcs
the last coordinate in Zoom denotes T, not the foot. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc
open Horizontal
variable {n N : ℕ} {K : Set BasePoint} {v c a k T r : ℝ}
  {b : Chart K (n+1)} {w : Weight b (N+1)} {p : Settings} {z : Zoom}

def revZ (z : Zoom) : Zoom := (z.1,swap z.2)
def field (c : ℝ) (z : Zoom) := z.2.1.actual (c*z.1)
def heightQ (c : ℝ) (z : Zoom) := Q c (zoom z)
def scaleD (c : ℝ) (z : Zoom) := (c*z.1)^2
def testD (c : ℝ) (z : Zoom) := (field c z).D (scaleD c z) (heightQ c z)

@[fun_prop] lemma revZ_c {s : ℕ∞ω} : ContDiff ℝ s revZ :=
  contDiff_fst.prodMk (swap_c.comp contDiff_snd)

@[fun_prop] lemma scaleD_c {s : ℕ∞ω} (c : ℝ) : ContDiff ℝ s (scaleD c) := by
  unfold scaleD;fun_prop

lemma revZ_zoom (z : Zoom) : zoom (revZ z) = swap (zoom z) := by
  simp [revZ,swap,zoom,Settings.flip,Settings.stretch,Settings.m,Settings.a,Settings.k,
    Settings.b,Settings.g,Settings.δ]

lemma actual_zoom (c : ℝ) (z : Zoom) : (zoom z).1.actual c = field c z :=
  Settings.stretch_real _ _ _

namespace Side
variable (f : Side w c v a k T)

def Y (z : Zoom) : Zoom := (z.1,z.2.1,f.L (zoom z))
def reduced (z : Zoom) := w.reduced c (fixedV v) (f.Y z)

lemma zoomY (z : Zoom) : zoom (f.Y z) = f.entry (zoom z) := rfl

lemma P_eq (hr : 0 < z.1) (h : f.Live (zoom z)) :
    f.reduced z = f.P (scaleD c z) (zoom z) :=
  w.reduced_eq _ f.exit.scale hr z.2.1 h.good.sign.le

lemma Y0 (h : p.δ = 0) (f : Side w c v p.a p.k T) :
    f.Y (0,p,T) = (0,p,foot p.a p.k T) := by
  simp only [Y,zoom_zero h,f.entrance.value]

lemma Y_c (h : p.δ = 0) (f : Side w c v p.a p.k T) :
    ContDiffAt ℝ (n+2:ℕ) f.Y (0,p,T) := by
  have hi := f.entrance.smooth
  rw [← zoom_zero h T] at hi
  exact contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk
    (hi.comp _ (f := zoom) zoom_c.contDiffAt))

lemma reduced_c (h : p.δ = 0) (f : Side w c v p.a p.k T) :
    ContDiffAt ℝ n f.reduced (0,p,T) := by
  have hf := w.reduced_c (Nat.succ_pos _) h f.exit f.norm
    (f.entrance.reg.foot_pos p.a).le (V := fixedV v) f.level.1 contDiffAt_const
  rw [← f.Y0 h] at hf
  exact hf.comp _ (f := f.Y) ((f.Y_c h).of_le (by simp))

lemma reduced0 (h : p.δ = 0) (f : Side w c v p.a p.k T) :
    f.reduced (0,p,T) = leading (p,foot p.a p.k T) := by
  rw [reduced,f.Y0 h,w.reduced_zero (Nat.succ_pos _)]

end Side

end CrossZero.UpperArc
