module

public import CrossZero.CornerSeed

@[expose] public section

/-! Smooth extension of the projected left label divided by w. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Corner
open Horizontal Fiber Saddle
variable {c s t u v a w κ y : ℝ} {p : Settings} {x : Family} {z : Plane}

variable {r : Frame c}

variable {e : End c} {g : Graph c} {d : Factor e r.g}

variable {K : Set BasePoint} {n N : ℕ} {b : Chart K (n+1)}
  {M : ℝ}

namespace Left
variable {q s₀ v₀ : ℝ} {y₀ : Trial}

variable {l τ β b₀ m : ℝ}

def den (r : Frame c) (κ : ℝ) (y : Trial) :=
  -(stop r κ y).2 + Peak.d c y.1.1*(y.1.2*(stop r κ y).1)^2
def unit (r : Frame c) (κ : ℝ) (y : Trial) := (stop r κ y).1/den r κ y
def coord (r : Frame c) (κ : ℝ) (y : Trial) := y.1.2*unit r κ y
def vert (r : Frame c) (κ : ℝ) (y : Trial) := (1+coord r κ y)/den r κ y
def state (r : Frame c) (κ : ℝ) (y : Trial) : Horizontal.State :=
  (c,atFoot (y.1.1,coord r κ y),vert r κ y)
def gain (r : Frame c) (b : Chart K (n+1)) (κ : ℝ) (y : Trial) :=
  unit r κ y * Real.exp (b.theta (state r κ y))
def normal (r : Frame c) (b : Chart K (n+1)) (κ : ℝ) (y : Trial) :=
  (b.rect (state r κ y)).2.2
def edge (c u : ℝ) : Horizontal.State := (c,atFoot (origin,0),u)

lemma decode {y : Trial} (hw : 0 < y.1.2) (hp : 0 < (stop r κ y).1) (hd : 0 < den r κ y) :
    (finish r κ y).1 < 0 ∧ ratio (finish r κ y) = coord r κ y ∧
      encode c y.1.1 (finish r κ y) = state r κ y := by
  have he : (finish r κ y).1 = -(den r κ y)/(y.1.2*(stop r κ y).1) := by
    simp only [finish,Left.pos,point,scale,den]
    field_simp
    ring
  have hr : ratio (finish r κ y) = coord r κ y := by
    rw [ratio,he,coord,unit]
    field_simp
  refine ⟨he.trans_lt (div_neg_of_neg_of_pos (neg_neg_of_pos hd) (mul_pos hw hp)),hr,?_⟩
  rw [encode,verticalScale,hr,state]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  change 1/(y.1.2*(stop r κ y).1)*coord r κ y*(1+coord r κ y) = vert r κ y
  rw [vert,coord,unit]
  field_simp

namespace Start
variable (h : Start r κ)
include h

lemma den_ref (hq : 0 < run r κ u) : den r κ (tip,u) = 1/u := by
  rw [den,(h.stop_ref hq).2];simp [tip,neg_div]
lemma state_ref (hq : 0 < run r κ u) : state r κ (tip,u) = edge c u := by
  simp [state,coord,vert,edge,h.den_ref hq]
lemma gain_pos (b : Chart K (n+1)) (hu : 0 < u) (hq : 0 < run r κ u) :
    0 < gain r b κ (tip,u) := by
  rw [gain,unit,h.den_ref hq]
  exact mul_pos (div_pos (h.stop_ref hq).1 (one_div_pos.mpr hu)) (Real.exp_pos _)
lemma den_c (hu : 0 < u) (hq : 0 < run r κ u) :
    ContDiffAt ℝ 16 (den r κ) (tip,u) := by
  have hd : ContDiffAt ℝ 16 (fun y : Trial => Peak.d c y.1.1) (tip,u) := by
    unfold Peak.d Settings.m Settings.δ;fun_prop
  have hs := h.stop_c hu hq
  exact hs.snd.neg.add (hd.mul ((contDiffAt_fst.snd.mul hs.fst).pow 2))
lemma unit_c (hu : 0 < u) (hq : 0 < run r κ u) :
    ContDiffAt ℝ 16 (unit r κ) (tip,u) :=
  (h.stop_c hu hq).fst.div (h.den_c hu hq) (by rw [h.den_ref hq];positivity)
lemma state_c (hu : 0 < u) (hq : 0 < run r κ u) :
    ContDiffAt ℝ 16 (state r κ) (tip,u) := by
  have ht := contDiffAt_fst.snd.mul (h.unit_c hu hq)
  have hf : ContDiffAt ℝ 16 atFoot (origin,coord r κ (tip,u)) := foot_c (by simp [coord])
  exact contDiffAt_const.prodMk ((hf.comp (tip,u) (f := fun y : Trial => (y.1.1,coord r κ y))
    (contDiffAt_fst.fst.prodMk ht)).prodMk ((contDiffAt_const.add ht).div (h.den_c hu hq)
      (by rw [h.den_ref hq];positivity)))

lemma gain_c (b : Chart K (8+1)) (hu : 0 < u) (hq : 0 < run r κ u) :
    ContDiffAt ℝ 10 (gain r b κ) (tip,u) :=
  ((h.unit_c hu hq).of_le (by norm_num)).mul
    (b.theta_c.contDiffAt.comp _ (f := state r κ) ((h.state_c hu hq).of_le (by norm_num))).exp

end Start
end Left
end CrossZero.UpperArc.Corner
