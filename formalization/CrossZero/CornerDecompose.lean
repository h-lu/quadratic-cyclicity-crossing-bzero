module

public import CrossZero.CornerAction

@[expose] public section

/-! Separate the endpoint term from the first power of the
attenuation. No division by the vanishing flight occurs on the face. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Corner
open Horizontal Fiber Saddle
variable {c s t u v a w κ y : ℝ} {p : Settings} {x : Family} {z : Zoom}

variable {K : Set BasePoint} {N : ℕ} {b : Chart K (8+1)}
  {W : Weight b (N+1)} {M : ℝ}
open Peak (atTime)

namespace Pair
variable (h : Pair W c v)

abbrev Base := ℝ × Settings
def radial (z : Zoom) := W.reduced c (fixedV v) (z.1,z.2.1.flip,h.g.R (zoom z))
def rightAt (x : Base × ℝ) := h.radial (x.1.1,x.1.2,x.2)
def η (z : Zoom) := h.d.E (zoom z)
def input (z : Zoom) : Base × ℝ := ((z.1,z.2.1),h.η z)
def ρ (z : Zoom) := h.radial (atTime z 0)
def P (z : Zoom) := divide h.rightAt (h.input z)
def A (z : Zoom) := h.U (h.launch (zoom z))
def G (z : Zoom) := h.lrate (zoom z) - scaleD c z*h.pl z*h.E (zoom z)
def H₁ (z : Zoom) := h.A z*h.pl z - h.P z*h.G z

lemma separate (z : Zoom) : h.pr z = h.ρ z + h.η z*h.P z := by
  rw [P,show h.η z = (h.input z).2 from rfl,divide_mul]
  change h.pr z = h.ρ z+(h.pr z-h.ρ z)
  ring

lemma decompose (z : Zoom) : h.num z = -h.ρ z*h.G z+h.η z*h.H₁ z := by
  rw [num,sectionN,h.separate,H₁,G,A,E,rrate,η]
  ring

lemma radial_c (hd : p.δ = 0) (hk : p.k = 0) (ha : p.a = 1) :
    ContDiffAt ℝ 8 h.radial (0,p,0) := by
  have ht := h.g.smooth
  have he : zoom (0,p,0) = tip := face hd hk ha
  rw [← he] at ht
  have ho := h.right.exit
  have hn := h.right.norm
  have hk' : p.flip.k = 0 := hk
  have ha' : p.flip.a = -1 := by simp [ha]
  have hd' : p.flip.δ = 0 := by simp [hd]
  rw [show atLimit (-1) 0 = atLimit p.flip.a p.flip.k by rw [ha',hk']] at ho hn
  have hf := W.reduced_c (Nat.succ_pos _) hd' ho hn zero_le_one
    (V := fixedV v) h.right.level contDiffAt_const
  have hh : h.g.R (zoom (0,p,0)) = 1 := he ▸ h.g.value
  rw [← hh] at hf
  exact hf.comp ((0:ℝ),p,(0:ℝ)) (f := fun z : Zoom => (z.1,z.2.1.flip,h.g.R (zoom z)))
    (contDiffAt_fst.prodMk ((revZ_c.contDiffAt.snd.fst).prodMk ((ht.of_le (by norm_num)).comp _
      (f := zoom) zoom_c.contDiffAt)))


lemma η_c : ContDiff ℝ 16 h.η := h.d.smooth.comp zoom_c
lemma input_c : ContDiff ℝ 16 h.input :=
  (contDiff_fst.prodMk contDiff_snd.fst).prodMk h.η_c

lemma ρ_c (hd : p.δ = 0) (hk : p.k = 0) (ha : p.a = 1) :
    ContDiffAt ℝ 8 h.ρ (0,p,0) :=
  (h.radial_c hd hk ha).comp _ (f := fun z => atTime z 0)
    (contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk contDiffAt_const))

lemma η0 (hd : p.δ = 0) (hk : p.k = 0) (ha : p.a = 1) :
    h.η (0,p,0) = 0 := by rw [η,face hd hk ha];exact h.d.E0

lemma P_c (hd : p.δ = 0) (hk : p.k = 0) (ha : p.a = 1) :
    ContDiffAt ℝ 7 h.P (0,p,0) := by
  have hi : ContDiffAt ℝ 8 h.rightAt (((0:ℝ),p),0) :=
    (h.radial_c hd hk ha).comp _ (f := fun x : Base × ℝ => (x.1.1,x.1.2,x.2))
      (contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.prodMk contDiffAt_snd))
  have hh := divide_smooth_zero (n := 6) hi
  rw [← show h.input (0,p,0) = ((0,p),0) from Prod.ext rfl (h.η0 hd hk ha)] at hh
  exact hh.comp _ (f := h.input) (h.input_c.of_le (by norm_num)).contDiffAt

lemma pull {n : ℕ∞ω} {F : Family → ℝ} (hd : p.δ = 0) (hk : p.k = 0) (ha : p.a = 1)
    (hf : ContDiffAt ℝ n F tip) :
    ContDiffAt ℝ n (fun z => F (zoom z)) (0,p,0) := by
  rw [← show zoom (0,p,0) = tip from face hd hk ha] at hf
  exact hf.comp _ (f := zoom) zoom_c.contDiffAt

lemma A_c (hd : p.δ = 0) (hk : p.k = 0) (ha : p.a = 1) :
    ContDiffAt ℝ 9 h.A (0,p,0) := pull hd hk ha (h.eval_c (by norm_num) h.U_c)

lemma G_c (hd : p.δ = 0) (hk : p.k = 0) (ha : p.a = 1) :
    ContDiffAt ℝ 8 h.G (0,p,0) :=
  ((pull hd hk ha h.lrate_c).of_le (by norm_num)).sub
    (((scaleD_c c).contDiffAt.mul (h.pl_c hd hk ha)).mul (pull hd hk ha h.E_c))

lemma H₁_c (hd : p.δ = 0) (hk : p.k = 0) (ha : p.a = 1) :
    ContDiffAt ℝ 7 h.H₁ (0,p,0) :=
  (((h.A_c hd hk ha).of_le (by norm_num)).mul ((h.pl_c hd hk ha).of_le (by norm_num))).sub ((h.P_c hd hk ha).mul ((h.G_c hd hk ha).of_le (by norm_num)))

end Pair
end CrossZero.UpperArc.Corner
