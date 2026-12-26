module

public import CrossZero.HorizontalExit

@[expose] public section

/-! Smooth terminal hit on a common neighbourhood of the exit section.
We retain the sign of the transverse derivative at zero normal amplitude. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Horizontal
open Fiber Saddle
variable {c : ℝ} {n : ℕ} {K : Set BasePoint} {p : Settings} {b : Chart K n}

namespace Chart
variable (b : Chart K n)
def outlet (c : ℝ) (z : Settings × ℝ) := b.read c z.1 1 z.2

def mark (c : ℝ) (z : Settings × ℝ) : Mark :=
  ((z.1.actual c,(b.outlet c z).1),q (b.outlet c z))

def finish (c : ℝ) (z : Settings × ℝ) := L (b.mark c z)

lemma ini_mark (c : ℝ) (z : Settings × ℝ) :
    ini (b.mark c z) = ((z.1.actual c).field,b.outlet c z) := by
  simp [ini,mark,q]

lemma finish_eq (c : ℝ) (z : Settings × ℝ) :
    b.finish c z = landing b c z.1 1 z.2 := by
  rw [finish,L,landed,ini_mark]
  rfl

def unitFactor (c : ℝ) (z : Settings × ℝ) :=
  let x := b.back (exitSection c z)
  (Real.exp (b.tau x) * den x.1 x.2.1)⁻¹
end Chart

namespace Exit
variable (e : Exit b c p)
include e

lemma sign : -1/c < 0 := div_neg_of_neg_of_pos (by norm_num) e.scale
lemma drift : p.δ = 0 := congrArg Params.δ e.base

lemma mark_base : b.mark c (p,0) = (((0:Params),-1/c),0) := by
  simp [Chart.mark,Chart.outlet,e.read_base,e.base,q]

lemma den_base : den (b.back (exitSection c (p,0))).1 (b.back (exitSection c (p,0))).2.1 = c^2 := by
  rw [e.section_base]
  simp [den,e.center,ray,BasePoint.u]

lemma outlet_c : ContDiffAt ℝ (n+1:ℕ) (b.outlet c) (p,0) := by
  have ha := e.back_c
  have hd : ContDiffAt ℝ (n+1:ℕ) (fun x : Settings × ℝ =>
      den (b.back (exitSection c x)).1 (b.back (exitSection c x)).2.1) (p,0) := by
    unfold den Settings.m BasePoint.u
    exact ((ha.fst.pow 2).mul ha.snd.fst.snd.fst).mul
      (ha.snd.fst.fst.fst.fst.add ha.snd.fst.snd.fst)
  have hn : (b.back (exitSection c (p,0))).1*(b.back (exitSection c (p,0))).2.1.u ≠ 0 := by
    rw [e.section_base]
    simpa using e.scale.ne'
  exact (contDiffAt_const.div (ha.fst.mul ha.snd.fst.snd.fst) hn).prodMk
    ((ha.snd.snd.div hd (by rw [e.den_base];exact pow_ne_zero _ e.scale.ne')).sub contDiffAt_const)

lemma mark_c : ContDiffAt ℝ (n+1:ℕ) (b.mark c) (p,0) :=
  (((actual_c c).comp contDiff_fst).contDiffAt.prodMk e.outlet_c.fst).prodMk
    (contDiffAt_const.add e.outlet_c.snd)

lemma clear : ∀ᶠ x : Settings × ℝ in 𝓝 (p,0),
    Clear (x.1.actual c).field (b.outlet c x) := by
  have h := (central_regular e.sign).2.2
  rw [← e.mark_base] at h
  simpa only [Chart.ini_mark] using e.mark_c.continuousAt.eventually h

lemma finish_c : ContDiffAt ℝ (n+1:ℕ) (b.finish c) (p,0) := by
  have hc : ContDiffAt ℝ (n+1:ℕ) L (b.mark c (p,0)) := by
    rw [e.mark_base]
    exact contDiffAt_const.add (((central_regular e.sign).1.of_le (by simp)).snd.snd)
  exact hc.comp _ (f := b.mark c) e.mark_c

lemma unit_pos : 0 < b.unitFactor c (p,0) := by
  dsimp only [Chart.unitFactor]
  rw [e.den_base]
  exact inv_pos.mpr (mul_pos (Real.exp_pos _) (pow_pos e.scale _))

lemma unit_c : ContDiffAt ℝ (n+1:ℕ) (b.unitFactor c) (p,0) := by
  have ha := e.back_c
  have hd : ContDiffAt ℝ (n+1:ℕ) (fun x : Settings × ℝ =>
      den (b.back (exitSection c x)).1 (b.back (exitSection c x)).2.1) (p,0) :=
    ((ha.fst.pow 2).mul ha.snd.fst.snd.fst).mul (ha.snd.fst.fst.fst.fst.add ha.snd.fst.snd.fst)
  refine (((b.tau_c.contDiffAt.comp _ (f := fun x => b.back (exitSection c x)) ha).exp).mul
    hd).inv ?_
  exact mul_ne_zero (Real.exp_pos _).ne' (by rw [e.den_base];exact pow_ne_zero _ e.scale.ne')

lemma mark_affine : ∀ᶠ w in 𝓝 (0:ℝ), (b.mark c (p,w)).2 = w*b.unitFactor c (p,w) := by
  have ht : ContinuousAt (fun w => (p,w)) (0:ℝ) := by fun_prop
  filter_upwards [ht.eventually e.inverse] with w hw
  let x := b.back (exitSection c (p,w))
  have hd : x.2.1.1.δ = 0 := (congrArg Settings.δ hw.back_base.2).trans e.drift
  have hg : Horizontal.graph b.A (x.1,x.2.1) = 0 := by simp [Horizontal.graph,value,pre,hd]
  have he : (x.2.2-Horizontal.graph b.A (x.1,x.2.1))*Real.exp (b.tau x) = w :=
    congrArg (fun z : State => z.2.2) hw.right
  rw [hg,_root_.sub_zero] at he
  change q (plane (x.1,x.2.1,x.2.2)) = w*(Real.exp (b.tau x)*den x.1 x.2.1)⁻¹
  rw [q_plane]
  set D := den x.1 x.2.1
  set E := Real.exp (b.tau x)
  have hn : E ≠ 0 := (Real.exp_pos _).ne'
  rw [← he,mul_inv,← mul_assoc,mul_inv_cancel_right₀ hn,div_eq_mul_inv]

end Exit
end CrossZero.Horizontal
