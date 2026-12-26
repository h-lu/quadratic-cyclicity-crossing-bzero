module

public import CrossZero.EquatorFlight

@[expose] public section

/-! Extend both the projected coordinate divided by s and the
normal coordinate smoothly to the equator. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Equator
open Horizontal Fiber
variable {p : Settings} {c s a u T : ℝ} {z : Plane} {x : Family}
variable {n : ℕ} {K : Set BasePoint} {b : Chart K n} {v M : ℝ}

def factor (c : ℝ) (y : Trial) :=
  1/((travel c y).1*(y.1.2+(travel c y).2))

def state (c : ℝ) (y : Trial) : State :=
  (c,atFoot (y.1.1,y.1.2*factor c y),(travel c y).2*factor c y*(1+y.1.2*factor c y))

def unit (b : Chart K n) (c : ℝ) (y : Trial) :=
  factor c y * Real.exp (b.theta (state c y))

def normal (b : Chart K n) (c : ℝ) (y : Trial) := (b.rect (state c y)).2.2

def edge (c a r : ℝ) : State := (c,atFoot (ref a,0),r)

lemma factor_tip (c : ℝ) (ha : -2 < a) (hu : 0 < u) :
    factor c (tip a,u) = 1/(u*Real.exp (-I a 1 u)) := by
  rw [factor,travel_tip _ ha hu];simp [tip]

lemma state_tip (c : ℝ) (ha : -2 < a) (hu : 0 < u) :
    state c (tip a,u) = edge c a (1/u) := by
  rw [state,travel_tip _ ha hu,factor_tip _ ha hu]
  simp [tip,edge,Real.exp_ne_zero]

lemma unit_pos (b : Chart K n) (c : ℝ) (ha : -2 < a) (hu : 0 < u) :
    0 < unit b c (tip a,u) := by
  rw [unit,factor_tip _ ha hu]
  positivity

lemma factor_c (hc : 0 < c) (ha : -2 < a) (hu : 0 < u) (n : ℕ) :
    ContDiffAt ℝ (n+1:ℕ) (factor c) (tip a,u) := by
  have ht := (travel_c hc ha hu n).1
  exact contDiffAt_const.div (ht.fst.mul (contDiffAt_fst.snd.add ht.snd))
    (by rw [travel_tip c ha hu];simp [tip,hu.ne'])

lemma state_c (hc : 0 < c) (ha : -2 < a) (hu : 0 < u) (n : ℕ) :
    ContDiffAt ℝ (n+1:ℕ) (state c) (tip a,u) := by
  have ht := (travel_c hc ha hu n).1
  have hf := factor_c hc ha hu n
  have hr := contDiffAt_fst.snd.mul hf
  have he : ContDiffAt ℝ (n+1:ℕ) atFoot ((tip a).1,(tip a).2*factor c (tip a,u)) :=
    foot_c (by simp [tip])
  exact contDiffAt_const.prodMk ((he.comp (tip a,u) (g := atFoot) (f := fun y : Trial => (y.1.1,y.1.2*factor c y))
    (contDiffAt_fst.fst.prodMk hr)).prodMk ((ht.snd.mul hf).mul (contDiffAt_const.add hr)))

lemma unit_c (b : Chart K n) (hc : 0 < c) (ha : -2 < a) (hu : 0 < u) :
    ContDiffAt ℝ (n+1:ℕ) (unit b c) (tip a,u) :=
  (factor_c hc ha hu n).mul (b.theta_c.contDiffAt.comp _ (state_c hc ha hu n)).exp

def good (b : Chart K n) (c a r : ℝ) :=
  ∀ᶠ y in 𝓝 (edge c a r), b.Valid y

lemma normal_c (hc : 0 < c) (ha : -2 < a) (hu : 0 < u) (hv : good b c a (1/u)) :
    ContDiffAt ℝ (n+1:ℕ) (normal b c) (tip a,u) := by
  have hh := (show ∀ᶠ y in 𝓝 (edge c a (1/u)), b.Valid y from hv).self_of_nhds.regular
  rw [← state_tip _ ha hu] at hh
  exact (hh.comp _ (state_c hc ha hu n)).snd.snd

lemma decode {y : Trial} (hs : 0 < y.1.2) (hu : 0 < (travel c y).1)
    (hw : 0 < (travel c y).2) :
    (xy y.1.2 (travel c y)).1 < 0 ∧
    ratio (xy y.1.2 (travel c y)) = y.1.2*factor c y ∧
    encode c y.1.1 (xy y.1.2 (travel c y)) = state c y := by
  have h : 0 < base 1 ((travel c y).2/y.1.2) := by unfold base;positivity
  have hr : ratio (xy y.1.2 (travel c y)) = y.1.2*factor c y := by
    simp only [ratio,xy,cart,base,factor]
    field_simp
  refine ⟨mul_neg_of_neg_of_pos (neg_neg_of_pos hu) h,hr,?_⟩
  rw [encode,state,verticalScale,hr]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  change (travel c y).2/y.1.2*(y.1.2*factor c y)*(1+y.1.2*factor c y) = _
  field_simp

lemma passage (hc : 0 < c) (ha : -2 < a) (hu : 0 < u) (hv : good b c a (1/u)) :
    ∀ᶠ y : Trial in 𝓝 (tip a,u), 0 < y.1.1.m → 0 < y.1.2 →
      Above (y.1.1.actual c).field (upperTurn y.1.1.δ (top c y.1))
        (b.read c y.1.1 (y.1.1.m*(y.1.2*unit b c y)) (normal b c y)) := by
  have he := (state_c hc ha hu n).continuousAt.tendsto
  rw [state_tip _ ha hu] at he
  have ht := (travel_c hc ha hu n).1.continuousAt.tendsto
  rw [travel_tip c ha hu] at ht
  filter_upwards [he.eventually hv,ht.fst_nhds.eventually (lt_mem_nhds hu),
    ht.snd_nhds.eventually (lt_mem_nhds (Real.exp_pos _)),(travel_c hc ha hu n).2] with y hy hz hw h hm hs
  obtain ⟨hx,hr,hv⟩ := decode hs hz hw
  have hi := Section.read b hc hm hx (hv.symm ▸ hy)
  rw [Section.label,Section.normal,hr,hv,mul_assoc y.1.2] at hi
  rw [unit,normal,hi]
  exact h hm hs

end CrossZero.UpperArc.Equator
