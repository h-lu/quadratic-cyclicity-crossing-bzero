module

public import CrossZero.PoleMotion
public import CrossZero.SmoothSlope

@[expose] public section

/-! Separate the limiting value from the ramified part of the
signed right capacity, including on the zero-capacity side. -/
noncomputable section
open Set Filter Topology Real
open scoped ContDiff
namespace CrossZero.UpperArc.Pole
open Horizontal Equator
open Saddle hiding ref tip
open Peak (turnY turnY_c)
variable {a c v M s l : ℝ} {K : Set BasePoint} {N J : ℕ}
    {b : Chart K (8+1)} {w : Weight b (N+1)} {p : Settings} {x : Family}
variable {z : Zoom}
namespace Shot
variable (f : Shot w c v a l J)

def Y (z : Zoom) : Zoom := (z.1,z.2.1,f.L (zoom z))
def reduced (z : Zoom) := w.reduced c (fixedV v) (f.Y z)
def starY (z : Zoom) : Zoom := (z.1,z.2.1,f.f.star (zoom z).1)
def endpoint (z : Zoom) := w.reduced c (fixedV v) (f.starY z)
def powZ (z : Zoom) := f.u.weight J (zoom z)
def unit (z : Zoom) := f.U (zoom z)
def delta (z : Zoom) := f.change (zoom z)

def lift (z : Zoom × ℝ) : Zoom := (z.1.1,z.1.2.1,f.f.star (zoom z.1).1+z.2)
def mark (z : Zoom) : Zoom × ℝ := (z,f.powZ z*f.f.A (zoom z))
def shift (z : Zoom) :=
  f.f.A (zoom z)*Fiber.divide (w.reduced c (fixedV v) ∘ f.lift) (f.mark z)

lemma decompose (z : Zoom) : f.reduced z = f.endpoint z + f.powZ z*f.shift z := by
  rw [shift,← mul_assoc]
  have hh := Fiber.divide_mul (w.reduced c (fixedV v) ∘ f.lift) (f.mark z)
  rw [show f.powZ z*f.f.A (zoom z) = (f.mark z).2 from rfl,hh]
  simp only [Function.comp_apply,lift,mark,add_zero]
  exact (add_sub_cancel _ _).symm

lemma cap_eq (hr : 0 < z.1) (hl : 0 < f.L (zoom z)) :
    f.reduced z = cap w c v (scaleD c z) (zoom z).1 (f.L (zoom z)) :=
  w.reduced_eq _ f.station.exit.scale hr z.2.1 hl.le

lemma zoom0 (hd : p.δ = 0) (hk : p.k = 1) :
    zoom (0,p,0) = (ref p.a,0) := by rw [zoom_zero hd,hk];rfl

variable (hd : p.δ = 0) (hk : p.k = 1) (j : Shot w c v p.a l J)

include hd hk in
lemma base_zoom {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {r : ℕ∞ω}
    {u : Family → F} (hu : ContDiffAt ℝ r u (ref p.a,0)) :
    ContDiffAt ℝ r (u ∘ zoom) (0,p,0) := by
  rw [← zoom0 hd hk] at hu
  exact hu.comp _ zoom_c.contDiffAt

include hd hk in
lemma powZ_c : ContDiffAt ℝ 8 j.powZ (0,p,0) :=
  base_zoom hd hk (Branch.weight_c j.order).1

include hd hk in
lemma unit_c : ContDiffAt ℝ 7 j.unit (0,p,0) := base_zoom hd hk j.U_c

include hd hk in
lemma delta_c : ContDiffAt ℝ 6 j.delta (0,p,0) := base_zoom hd hk j.change_c

include hd hk j in
lemma P_c : ContDiffAt ℝ 8 (w.reduced c (fixedV v)) (0,p,l) := by
  have he : Exit b c (atLimit p.a p.k) := by rw [hk];exact j.station.exit
  have hn : 0 < w.normValue c (atLimit p.a p.k) := by rw [hk];exact j.station.norm
  exact w.reduced_c (Nat.succ_pos _) hd he hn j.e.ray.pos.le j.station.level contDiffAt_const

include hd hk in
lemma star_c : ContDiffAt ℝ 8 (fun z : Zoom => j.f.star (zoom z).1) (0,p,0) :=
  base_zoom hd hk ((j.f.star_c.of_le (by norm_num : (8:ℕ∞ω) ≤ 10)).comp
    (ref p.a,0) (f := @Prod.fst Settings ℝ) contDiffAt_fst)

include hd hk in
lemma endpoint_c : ContDiffAt ℝ 8 j.endpoint (0,p,0) := by
  have hs : ContDiffAt ℝ 8 j.starY (0,p,0) :=
    contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk (star_c hd hk j))
  have hh : j.starY (0,p,0) = (0,p,l) := by rw [starY,zoom0 hd hk,j.f.star0]
  have he := P_c hd hk j
  rw [← hh] at he
  exact he.comp _ (f := j.starY) hs

include hd hk in
lemma shift_c : ContDiffAt ℝ 7 j.shift (0,p,0) := by
  let x : Zoom := (0,p,0)
  have hs : ContDiffAt ℝ 8 j.lift (x,0) := by
    have he := (star_c hd hk j).comp (x,(0:ℝ)) (f := Prod.fst) contDiffAt_fst
    exact contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.fst.prodMk (he.add contDiffAt_snd))
  have hh : j.lift (x,0) = (0,p,l) := by simp only [x,lift,zoom0 hd hk,j.f.star0,add_zero]
  have he := P_c hd hk j
  rw [← hh] at he
  have hc := Fiber.divide_smooth_zero (n := 6) (he.comp _ (f := j.lift) hs)
  have ha := base_zoom hd hk j.f.smooth
  have hm : ContDiffAt ℝ 8 j.mark x := contDiffAt_id.prodMk ((powZ_c hd hk j).mul ha)
  have hz : j.mark x = (x,0) := by simp only [x,mark,powZ,zoom0 hd hk,(Branch.weight_c j.order).2,zero_mul]
  rw [← hz] at hc
  exact (ha.of_le (by norm_num)).mul (hc.comp _ (f := j.mark) (hm.of_le (by norm_num)))

end Shot
end CrossZero.UpperArc.Pole
