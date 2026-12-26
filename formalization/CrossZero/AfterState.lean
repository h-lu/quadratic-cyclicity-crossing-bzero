module

public import CrossZero.AfterNormal

@[expose] public section

/-! A regular extension of the encoded state and of the projected
foot divided by the reciprocal parameter. -/
noncomputable section
open Set Filter Topology Real
open scoped ContDiff
namespace CrossZero.UpperArc.Double.After
open Horizontal Fiber Equator Pole
open Saddle hiding ref tip
variable {a c l t s u v r e U V κ : ℝ} {p : Settings} {x : Family} {z : Plane}
  {K : Set BasePoint} {n : ℕ} {b : Chart K n} {g : Sector c κ}
variable (h : Box g a e) (hr : r ∈ Ioo e (endR a))

def den (g : Sector c κ) (a : ℝ) (y : Trial) :=
  (finish g a y).1*(T a y.1.2+(finish g a y).2)
def rel (g : Sector c κ) (a : ℝ) (y : Trial) := T a y.1.2 / den g a y
def state (g : Sector c κ) (a : ℝ) (y : Trial) : Horizontal.State :=
  (c,atFoot (y.1.1,rel g a y),(finish g a y).2/den g a y*(1+rel g a y))
def gain (g : Sector c κ) (b : Chart K n) (a : ℝ) (y : Trial) :=
  A a y.1.2 / den g a y * exp (b.theta (state g a y))
def level (g : Sector c κ) (b : Chart K n) (a : ℝ) (y : Trial) :=
  (b.rect (state g a y)).2.2

include h hr
lemma den_ref : den g a ((baseP,e),r) = A a r := by
  have hp := h.lo.trans_lt hr.1
  rw [den,finish_ref h hr]
  change 1/r * (T a e + (T a r - T a e)) = _
  rw [add_sub_cancel,T]
  field_simp

lemma state_ref : state g a ((baseP,e),r) = image c a e r := by
  simp only [state,rel,den_ref h hr,finish_ref h hr,image,footR,rise]

lemma gain_ref (b : Chart K n) (hv : rangeOK b c a e r) :
    e * gain g b a ((baseP,e),r) = e := by
  rw [gain,state_ref h hr,den_ref h hr,← mul_assoc,← mul_div_assoc]
  exact label_eq h.pos ⟨h.lo,h.below⟩ ⟨hr.1,hr.2.trans (end_lt h.pos)⟩ hv

lemma level_ref (b : Chart K n) :
    level g b a ((baseP,e),r) = normal b c a e r := by
  rw [level,state_ref h hr,rect_image]

lemma gain_pos (b : Chart K n) : 0 < gain g b a ((baseP,e),r) := by
  rw [gain,den_ref h hr]
  exact mul_pos (div_pos (A_pos h.pos h.below) (A_pos h.pos (hr.2.trans (end_lt h.pos)))) (exp_pos _)

lemma den_c : ContDiffAt ℝ 16 (den g a) ((baseP,e),r) := by
  have ht := (T_c a h.below 16).comp ((baseP,e),r) (f := fun y : Trial => y.1.2) contDiffAt_fst.snd
  exact (finish_c h hr).fst.mul (ht.add (finish_c h hr).snd)

lemma state_c : ContDiffAt ℝ 16 (state g a) ((baseP,e),r) := by
  have ht := (T_c a h.below 16).comp ((baseP,e),r) (f := fun y : Trial => y.1.2) contDiffAt_fst.snd
  have hn := (den_ref h hr).trans_gt (A_pos h.pos (hr.2.trans (end_lt h.pos)))
  have hs : ContDiffAt ℝ 16 (rel g a) ((baseP,e),r) := ht.div (den_c h hr) hn.ne'
  have hf : ContDiffAt ℝ 16 atFoot (baseP,rel g a ((baseP,e),r)) := by
    apply foot_c
    change 1+ T a e / den g a ((baseP,e),r) ≠ 0
    exact (add_pos_of_pos_of_nonneg one_pos (div_nonneg h.nonneg hn.le)).ne'
  exact contDiffAt_const.prodMk ((hf.comp ((baseP,e),r) (f := fun y : Trial => (y.1.1,rel g a y))
    (contDiffAt_fst.fst.prodMk hs)).prodMk
      (((finish_c h hr).snd.div (den_c h hr) hn.ne').mul (contDiffAt_const.add hs)))

lemma gain_c (b : Chart K (8+1)) : ContDiffAt ℝ 10 (gain g b a) ((baseP,e),r) := by
  have ht := (A_c a h.below 10).comp ((baseP,e),r) (f := fun y : Trial => y.1.2) contDiffAt_fst.snd
  have hn := (den_ref h hr).trans_gt (A_pos h.pos (hr.2.trans (end_lt h.pos)))
  exact (ht.div ((den_c h hr).of_le (by norm_num)) hn.ne').mul
    ((b.theta_c.contDiffAt.comp _ (f := state g a) ((state_c h hr).of_le (by norm_num))).exp)

end CrossZero.UpperArc.Double.After
