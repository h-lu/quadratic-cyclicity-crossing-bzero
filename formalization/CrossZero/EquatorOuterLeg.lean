module

public import CrossZero.EquatorRaySlope
public import CrossZero.FiniteCritical

@[expose] public section

/-! The common singular logarithm of reciprocal height cancels in
the two genuine slope actions. The remainder keeps the correct
coefficient of the log of each smooth positive upper factor. -/
noncomputable section
open Set Filter Topology Real
open scoped ContDiff
namespace CrossZero.UpperArc.Equator
open Horizontal Saddle
variable {a c v M s : ℝ} {N : ℕ}
    {b : Chart (outer M) (8+1)} {w : Weight b (N+1)} {p : Settings} {x : Family}
variable {z : Zoom}
variable {f : Leg w c v a} {g : Leg w c v (-a)}
open Center
variable {A G α k : ℝ}
open Peak (twist untwist twist_c twist_zero twist_cancel)
variable {ι : Type*} {F : Filter ι} {Z : ι → Zoom} {ρ : ι → ℝ} {j r β : ℝ}
variable (f g)

namespace Leg

def adjust (z : Zoom) :=
  (scaleD c z-1)*log (f.U (zoom z))-scaleD c z*f.logRate (zoom z)

def smoothCost (z : Zoom) := w.largeSlope c (fixedV v) (f.Y z)+f.adjust z

lemma Y_zero (p : Settings) : f.Y (0,p,0) = (0,p,0) := by simp [Y,zoom]

lemma Y_c (hd : p.δ = 0) (hk : p.k = 1) (ha : p.a = a) :
    ContDiffAt ℝ 8 f.Y (0,p,0) := by
  have ht := f.L_c
  rw [← zoom_tip hd hk ha] at ht
  exact contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk
    ((ht.of_le (by norm_num)).comp _ (f := zoom) zoom_c.contDiffAt))

lemma adjust_c (hd : p.δ = 0) (hk : p.k = 1) (ha : p.a = a) :
    ContDiffAt ℝ 8 f.adjust (0,p,0) := by
  have hu := (f.smooth_part hd hk ha).2.2
  have ht := f.logRate_c
  have hp := f.pos
  rw [← zoom_tip hd hk ha] at ht hp
  exact (((scaleD_c c).contDiffAt.sub contDiffAt_const).mul (hu.log hp.ne')).sub
    ((scaleD_c c).contDiffAt.mul ((ht.of_le (by norm_num)).comp _ (f := zoom) zoom_c.contDiffAt))

include f in
lemma large_at (hM : Fits M a 1) (ho : Far p) (hk : p.k = 1) (ha : p.a = a) :
    ∃ ε, w.LargeAt c v ε p 0 := by
  obtain ⟨ε,hv,hh⟩ := f.station.valid
  have hf := f.station.exit
  have hn := f.station.norm
  have hu := hM.2.1
  rw [← hk,← ha] at hf hn hh hu
  obtain ⟨hl,hr⟩ := w.large_smooth (Nat.succ_pos _) (Nat.succ_pos _) ho.1 ho.2.2.1 ho.2.1
    ho.2.2.2 (y := 0) le_rfl hf hn (V := fixedV v) hv.1 contDiffAt_const
  exact ⟨ε,hl,hr,w.large_near (Nat.succ_pos _) (Nat.succ_pos _)
    hM.1 hu ho.2.2.1 ho.1 ho.2.2.2 le_rfl hf hn hh hv⟩

include f in
lemma near_at (hs : b.Slow c) (hd : p.δ = 0) (hk : p.k = 1) (ha : p.a = a) :
    ∃ ε, w.Near c v ε p 0 := by
  obtain ⟨ε,hv,hh⟩ := f.station.valid
  have hf := f.station.exit
  have hn := f.station.norm
  rw [← hk,← ha] at hf hn hh
  exact ⟨ε,w.near (Nat.succ_pos _) (Nat.succ_pos _) hd le_rfl hf hs hn hh hv.1⟩

lemma smoothCost_c (hM : Fits M a 1) (ho : Far p) (hk : p.k = 1) (ha : p.a = a) :
    ContDiffAt ℝ 8 f.smoothCost (0,p,0) := by
  obtain ⟨_,_,hr,_⟩ := f.large_at hM ho hk ha
  rw [← f.Y_zero p] at hr
  exact ((hr.of_le (by norm_num)).comp _ (f := f.Y) (f.Y_c ho.2.2.1 hk ha)).add
    (f.adjust_c ho.2.2.1 hk ha)

end Leg

def fine (z : Zoom) := g.smoothCost (revZ z)-f.smoothCost z
def correction (z : Zoom) := g.adjust (revZ z)-f.adjust z

lemma fine_c (hM : Fits M a 1) (ho : Far p) (hk : p.k = 1) (ha : p.a = a) :
    ContDiffAt ℝ 8 (fine f g) (0,p,0) :=
  ((g.smoothCost_c (p := p.flip) hM.neg ho.flip hk (by simp [ha])).comp ((0:ℝ),p,(0:ℝ)) (f := revZ)
    revZ_c.contDiffAt).sub (f.smoothCost_c hM ho hk ha)

lemma fine_zero (hm : f.U = g.U) (z : Zoom) (hz : revZ z = z) : fine f g z = 0 := by
  simp [fine,hz,Leg.smoothCost,Leg.Y,Leg.L,Leg.adjust,Leg.logRate,Leg.rate,hm]

lemma fine_axis (hm : f.U = g.U) (hβ : |β| < 2) :
    fine f g (ray 0 β) = β*(-Real.pi/Real.sqrt (4-β^2)) := by
  let p := large 0 β
  have hb : |p.flip.b| < 2 := by rw [Settings.flip_b,abs_neg];exact hβ
  have hq : angle p.flip-angle p = Horizontal.angular (-β) :=
    angle_sub (p := p.flip) rfl hb rfl (by simp)
  rw [fine,Leg.smoothCost,Leg.smoothCost,show revZ (ray 0 β) = (0,p.flip,0) from rfl,
    show ray 0 β = (0,p,0) from rfl,g.Y_zero,f.Y_zero,w.largeSlope_zero _ _ (p := p.flip) rfl,
    w.largeSlope_zero _ _ (p := p) rfl]
  have he : g.adjust (0,p.flip,0) = f.adjust (0,p,0) := by
    rw [Leg.adjust,Leg.adjust,zoom_zero (p := p.flip) (by simp [p,large,Settings.δ]),
      zoom_zero (p := p) rfl,hm]
    simp [scaleD,Settings.flip_a,p,large,Settings.a,Settings.k]
  rw [he,add_sub_add_right_eq_sub,hq,Far.unit_angle hβ]

end CrossZero.UpperArc.Equator
