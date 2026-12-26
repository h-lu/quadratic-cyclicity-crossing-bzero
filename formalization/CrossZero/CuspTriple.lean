module

public import CrossZero.CuspFlight

@[expose] public section

/-! The three intrinsic equations in the physical height coordinate.
We fix the positive logarithmic scale at one. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Cusp

open Mixed

variable {p : Params} {Q : ℝ}

lemma last_analytic {g : Params × ℝ → ℝ} {x : Params × ℝ}
    (hg : ContDiffAt ℝ ω g x) : ContDiffAt ℝ ω (Saddle.lastD g) x := by
  have hd : ContDiffAt ℝ ω (fun y => fderiv ℝ g y (0,1)) x :=
    (hg.fderiv_right (by simp)).clm_apply contDiffAt_const
  apply hd.congr_of_eventuallyEq
  filter_upwards [hg.eventually (by simp)] with y hy
  exact ((hy.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt y.2
    ((hasDerivAt_const _ y.1).prodMk (hasDerivAt_id' _))).deriv

theorem arrival_analytic {σ : ℝ} (h : p.transShot σ Q) :
    ContDiffAt ℝ ω (fun v : Params × ℝ => v.1.arrival σ v.2) (p,Q) :=
  contDiffAt_const.add (shot_analytic h).snd.snd

theorem f_analytic (h : p.openTurn Q) :
    ContDiffAt ℝ ω (fun v : Params × ℝ => v.1.f v.2) (p,Q) :=
  (arrival_analytic h.2.1).sub (arrival_analytic h.2.2)

theorem D_analytic (h : p.openTurn Q) :
    ContDiffAt ℝ ω (fun v : Params × ℝ => v.1.D 1 v.2) (p,Q) :=
  contDiffAt_const.mul (((last_analytic (arrival_analytic h.2.1)).div
    (last_analytic (arrival_analytic h.2.2)) h.slopes.2.ne).log h.ratio_pos.ne')

theorem slope_analytic (h : p.openTurn Q) :
    ContDiffAt ℝ ω (fun v : Params × ℝ => deriv (v.1.D 1) v.2) (p,Q) :=
  last_analytic (D_analytic h)

def jet (z : Params × ℝ) : Space :=
  (z.1.f z.2,z.1.D 1 z.2,deriv (z.1.D 1) z.2)

lemma jet_analytic (h : p.openTurn Q) : ContDiffAt ℝ ω jet (p,Q) :=
  (f_analytic h).prodMk ((D_analytic h).prodMk (slope_analytic h))

def Triple (p : Params) (Q : ℝ) : Prop :=
  p.openTurn Q ∧ p.f Q = 0 ∧ p.D 1 Q = 0 ∧ deriv (p.D 1) Q = 0

theorem triple_iff : Triple p Q ↔ p.openTurn Q ∧ jet (p,Q) = 0 := by
  simp [Triple,jet,Prod.ext_iff]

lemma Triple.root (h : Triple p Q) : p.root Q := ⟨h.1.1,h.1.passes,h.2.1⟩

lemma Triple.critical (h : Triple p Q) : deriv p.f Q = 0 :=
  (h.1.critical_iff one_ne_zero).mpr h.2.2.1

lemma Triple.scaled (h : Triple p Q) (d : ℝ) : p.D d Q = 0 ∧ deriv (p.D d) Q = 0 := by
  have he : p.D d = fun t => d*p.D 1 t := by ext; simp [Params.D]
  rw [he,deriv_const_mul _ ((h.1.D_smooth 1).self_of_nhds.differentiableAt (by simp))]
  simp only [h.2.2.1,h.2.2.2,mul_zero,and_self]

def unpack (v : Space × Space) : Params × ℝ :=
  (chosen v.1 v.2.1 v.2.2.1,v.2.2.2)

@[fun_prop] lemma unpack_analytic {n : ℕ∞ω} : ContDiff ℝ n unpack := by
  unfold unpack chosen
  fun_prop

@[fun_prop] lemma unpack_continuous : Continuous unpack := (unpack_analytic (n := 1)).continuous

def system (v : Space × Space) : Space × Space := (v.1,jet (unpack v))

lemma system_analytic {v : Space × Space} (h : (unpack v).1.openTurn (unpack v).2) :
    ContDiffAt ℝ ω system v :=
  contDiffAt_fst.prodMk ((jet_analytic h).comp (f := unpack) v unpack_analytic.contDiffAt)

def Solves (x y : Space) : Prop := Triple (chosen x y.1 y.2.1) y.2.2

theorem solves_iff {x y : Space} : Solves x y ↔
    (unpack (x,y)).1.openTurn y.2.2 ∧ system (x,y) = (x,0) := by
  simp only [Solves,triple_iff,system,unpack,Prod.mk.injEq,true_and]

end CrossZero.Cusp
