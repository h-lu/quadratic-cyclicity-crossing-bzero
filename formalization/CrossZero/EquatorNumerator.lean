module

public import CrossZero.EquatorDrift

@[expose] public section

/-! Smooth extension of the numerator before cancellation of the
reciprocal height. At height infinity both capacities agree exactly. -/
noncomputable section
open Set Filter Topology Real
open scoped ContDiff
namespace CrossZero.UpperArc.Equator
open Horizontal Saddle
variable {a c v M s : ℝ} {K : Set BasePoint} {N : ℕ}
    {b : Chart K (8+1)} {w : Weight b (N+1)} {p : Settings} {x : Family}
variable {z : Zoom}
variable {f : Leg w c v a} {g : Leg w c v (-a)}

lemma zoom_tip (hd : p.δ = 0) (hk : p.k = 1) (ha : p.a = a) :
    zoom (0,p,0) = tip a := by rw [zoom_zero hd,hk,ha];rfl

namespace Leg
variable (f : Leg w c v a)

def Y (z : Zoom) : Zoom := (z.1,z.2.1,f.L (zoom z))
def reduced (z : Zoom) := w.reduced c (fixedV v) (f.Y z)

lemma cap_eq (hr : 0 < z.1) (hl : 0 < f.L (zoom z)) :
    f.reduced z = cap w c v (scaleD c z) (zoom z).1 (f.L (zoom z)) :=
  w.reduced_eq _ f.station.exit.scale hr z.2.1 hl.le

lemma edge (p : Settings) (r : ℝ) :
    f.reduced (r,p,0) = p.g/(1-(c*r)^2*p.g) := by
  simp only [reduced,Y,zoom,zero,w.reduced_edge (Nat.succ_pos _)]

lemma smooth_reduced (hd : p.δ = 0) (hk : p.k = 1) (ha : p.a = a) :
    ContDiffAt ℝ 8 f.reduced (0,p,0) := by
  have ht := f.L_c
  rw [← zoom_tip hd hk ha] at ht
  have he : f.Y (0,p,0) = (0,p,0) := by simp [Y,zoom]
  have ho := f.station.exit
  have hn := f.station.norm
  rw [← hk,← ha] at ho hn
  have hf := w.reduced_c (Nat.succ_pos _) hd ho hn (y := 0) le_rfl
    (V := fixedV v) f.station.level contDiffAt_const
  rw [← he] at hf
  exact hf.comp _ (f := f.Y) (contDiffAt_fst.prodMk
    (contDiffAt_snd.fst.prodMk ((ht.of_le (by norm_num)).comp _ (f := zoom) zoom_c.contDiffAt)))

lemma smooth_part (hd : p.δ = 0) (hk : p.k = 1) (ha : p.a = a) :
    ContDiffAt ℝ 8 (f.rate ∘ zoom) (0,p,0) ∧ ContDiffAt ℝ 8 (f.change ∘ zoom) (0,p,0) ∧
      ContDiffAt ℝ 8 (f.U ∘ zoom) (0,p,0) := by
  have ht := f.rate_c
  have hv := f.change_c
  have hu := f.smooth
  rw [← zoom_tip hd hk ha] at ht hv hu
  exact ⟨(ht.of_le (by norm_num)).comp _ zoom_c.contDiffAt,hv.comp _ zoom_c.contDiffAt,
    (hu.of_le (by norm_num)).comp _ zoom_c.contDiffAt⟩

end Leg

variable (f g)

def numerator (z : Zoom) :=
  sectionN (scaleD c z) (f.reduced z) (g.reduced (revZ z))
    (f.rate (zoom z)) (g.rate (zoom (revZ z))) (f.change (zoom z)) (g.change (zoom (revZ z)))

lemma numerator_zero (r : ℝ) (p : Settings) : numerator f g (r,p,0) = 0 := by
  rw [numerator,show revZ (r,p,0) = (r,p.flip,0) from rfl,f.edge,g.edge,sectionN]
  simp [zoom]

lemma numerator_c (hd : p.δ = 0) (hk : p.k = 1) (ha : p.a = a) :
    ContDiffAt ℝ 8 (numerator f g) (0,p,0) := by
  have hd' : p.flip.δ = 0 := by simp [hd]
  have ha' : p.flip.a = -a := by simp [ha]
  obtain ⟨hl,hl',_⟩ := f.smooth_part hd hk ha
  obtain ⟨hr,hr',_⟩ := g.smooth_part hd' hk ha'
  have hf := f.smooth_reduced hd hk ha
  have hg := (g.smooth_reduced hd' hk ha').comp ((0:ℝ),p,0) (f := revZ) revZ_c.contDiffAt
  have hj := hr.comp ((0:ℝ),p,0) (f := revZ) revZ_c.contDiffAt
  have hj' := hr'.comp ((0:ℝ),p,0) (f := revZ) revZ_c.contDiffAt
  exact ((hj.mul hf).sub (hl.mul hg)).add
    ((((scaleD_c c).contDiffAt.mul hg).mul hf).mul (hj'.sub hl'))

lemma numerator_eq (hr : 0 < z.1) (h : PairAt w c v f g (zoom z)) :
    numerator f g z = physicalN f g (scaleD c z) (zoom z) := by
  have hg : 0 < g.L (zoom (revZ z)) := by rw [revZ_zoom];exact h.gates.right.sign
  rw [numerator,f.cap_eq hr h.gates.left.sign,g.cap_eq (z := revZ z) hr hg,revZ_zoom]
  rfl

end CrossZero.UpperArc.Equator
