module

public import CrossZero.CornerDerivative

@[expose] public section

/-! Actual stationary numerator in both lower scales. -/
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

def pl (z : Zoom) := W.reduced c (fixedV v) (z.1,z.2.1,h.L (zoom z))
def pr (z : Zoom) := W.reduced c (fixedV v) (z.1,z.2.1.flip,h.R (zoom z))
def num (z : Zoom) :=
  sectionN (scaleD c z) (h.pl z) (h.pr z) (h.lrate (zoom z)) (h.rrate (zoom z))
    (h.dl (zoom z)) (h.dr (zoom z))
def level (z : Zoom) (t : ℝ) := h.Q ((zoom z).1,t)
def allowed (z : Zoom) := 0 < z.1 ∧ h.live (zoom z)
def valid (z : Zoom) :=
  h.allowed z ∧ (UpperArc.field c z).openTurn (h.Q (zoom z))

def action (z : Zoom) (t : ℝ) :=
  -1/(deriv (h.level z) t*h.m ((zoom z).1,t)*h.pl (atTime z t)*h.pr (atTime z t))/scaleD c z

lemma face (hd : p.δ = 0) (hk : p.k = 0) (ha : p.a = 1) :
    zoom (0,p,t) = (origin,t) := by rw [zoom_zero hd,hk,ha]

lemma pl_c (hd : p.δ = 0) (hk : p.k = 0) (ha : p.a = 1) :
    ContDiffAt ℝ 8 h.pl (0,p,0) := by
  have ht := h.L_c
  have he : zoom (0,p,0) = tip := face hd hk ha
  rw [← he] at ht
  have ho := h.left.exit
  have hn := h.left.norm
  rw [show atLimit 1 0 = atLimit p.a p.k by rw [ha,hk]] at ho hn
  have hf := W.reduced_c (Nat.succ_pos _) hd ho hn (y := 0) le_rfl
    (V := fixedV v) h.left.level contDiffAt_const
  have hh : h.L (zoom (0,p,0)) = 0 := by rw [he];exact h.L0 _
  have hf' : ContDiffAt ℝ 8 (W.reduced c (fixedV v)) (0,p,h.L (zoom (0,p,0))) := by
    rw [hh];exact hf
  exact hf'.comp ((0:ℝ),p,(0:ℝ)) (f := fun z : Zoom => (z.1,z.2.1,h.L (zoom z)))
    (contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk ((ht.of_le (by norm_num)).comp _
      (f := zoom) zoom_c.contDiffAt)))

lemma pr_c (hd : p.δ = 0) (hk : p.k = 0) (ha : p.a = 1) :
    ContDiffAt ℝ 8 h.pr (0,p,0) := by
  have ht := h.R_c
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
  have hh : h.R (zoom (0,p,0)) = 1 := he ▸ h.R0
  rw [← hh] at hf
  exact hf.comp ((0:ℝ),p,(0:ℝ)) (f := fun z : Zoom => (z.1,z.2.1.flip,h.R (zoom z)))
    (contDiffAt_fst.prodMk ((revZ_c.contDiffAt.snd.fst).prodMk ((ht.of_le (by norm_num)).comp _
      (f := zoom) zoom_c.contDiffAt)))

lemma caps (hz : h.allowed z) (hg : Gates W c v (zoom z).1 (h.Q (zoom z))
    (h.L (zoom z)) (h.R (zoom z))) :
    h.pl z = UpperArc.cap W c v (scaleD c z) (zoom z).1 (h.L (zoom z)) ∧
    h.pr z = UpperArc.cap W c v (scaleD c z) (zoom z).1.flip (h.R (zoom z)) := by
  refine ⟨W.reduced_eq _ h.scale hz.1 _ hg.left.sign.le,?_⟩
  rw [pr,W.reduced_eq _ h.scale hz.1 _ hg.right.sign.le]
  have hh := congrArg Prod.fst (revZ_zoom (z.1,z.2.1,h.R (zoom z)))
  exact congrArg (fun p => UpperArc.cap W c v (scaleD c z) p (h.R (zoom z))) hh

lemma deriv_diff {F : ℝ → ℝ} (hf : ContDiffAt ℝ 2 F t) : DifferentiableAt ℝ (deriv F) t := by
  have hd : ContDiffAt ℝ 1 (fun u => fderiv ℝ F u 1) t :=
    (hf.fderiv_right (by norm_num)).clm_apply contDiffAt_const
  exact hd.differentiableAt one_ne_zero

end Pair
end CrossZero.UpperArc.Corner
