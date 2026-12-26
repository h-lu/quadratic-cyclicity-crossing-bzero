module

public import CrossZero.CuspMargin

@[expose] public section

/-! Uniform neighbourhood of each station. The logarithm of the
smooth outlet factor extends across stops, whereas the action is
differentiated only on the actual open paths. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Cusp
open Horizontal
variable {K : Set BasePoint} {n N : ℕ} {b : Chart K (n+1)} {W : Weight b (N+1)}
  {p : Settings} {x : BasePoint} {c a k θ l r u v y : ℝ}
open UpperArc
variable {z : Zoom}

def logUnit (W : Weight b (N+1)) (c v : ℝ) (x : Foot) :=
  Real.log (Saddle.lastD (b.finish c) (W.target c (fixedV v) x)*v*b.L c (fixedV v) x)

lemma logUnit_c (h : Station W c v a k) (hy : 0 ≤ y) :
    ContDiffAt ℝ 1 (logUnit W c v) (atLimit a k,y) := by
  have hr := (W.regular_base (Nat.succ_pos _) h.exit h.norm hy
    (V := fixedV v) h.level contDiffAt_const).self_of_nhds
  have ht := W.target_c h.norm (by simp) hy hr.inlet
  have hf := (Saddle.lastD_smooth hr.outlet).comp (atLimit a k,y)
    (f := W.target c (fixedV v)) (ht.of_le (by simp))
  have hl := b.L_c c hy hr.height hr.inlet
  have h₁ : ContDiffAt ℝ 1 (fun x => Saddle.lastD (b.finish c) (W.target c (fixedV v) x)*
      v*b.L c (fixedV v) x) (atLimit a k,y) :=
    ((hf.of_le (by norm_cast;omega)).mul contDiffAt_const).mul
      (hl.of_le (by norm_cast;omega))
  exact h₁.log (mul_ne_zero (mul_ne_zero hr.positive.ne' h.level.ne') hr.law.ne')

structure Inlet (W : Weight b (N+1)) (c v : ℝ) (x : Foot) : Prop where
  valid : ∃ ε, W.Valid c x.1 ε ∧ v ∈ Ioc (0:ℝ) ε
  reg : W.Regular c (fixedV v) x
  pos : 0 < x.2
  range : x.1.m*x.2 ∈ Ioo (0:ℝ) 1
  smooth : ContDiffAt ℝ (n+2:ℕ) (W.tail c (fixedV v)) x

lemma inlet_near (h : Station W c v a k) (hy : 0 ≤ y) :
    ∀ᶠ x : Foot in 𝓝 (atLimit a k,y), 0 < x.1.m → 0 < x.2 → Inlet W c v x := by
  have hr := W.regular_base (Nat.succ_pos _) h.exit h.norm hy
    (V := fixedV v) h.level contDiffAt_const
  have ht := W.tail_c (Nat.succ_pos _) h.exit h.norm hy (V := fixedV v) contDiffAt_const
  have hc : ContinuousAt (fun x : Foot => x.1.m*x.2) (atLimit a k,y) := by
    unfold Settings.m;fun_prop
  obtain ⟨ε,hv,hv'⟩ := h.valid
  filter_upwards [hr,ht.eventually (by simp),continuousAt_fst.eventually hv',
    hc.eventually (gt_mem_nhds (show (atLimit a k).m*y < 1 by simp))] with x hi ht' he hu hm hp
  exact ⟨⟨ε,he hm,hv⟩,hi,hp,⟨mul_pos hm hp,hu⟩,ht'⟩

def ClearPath (b : Chart K (n+1)) (c : ℝ) (x : Foot) :=
  allowed b c x.1 (x.1.m*x.2) 1

namespace Inlet
variable {x : Foot} (h : Inlet W c v x)
include h

lemma iff_factor : ClearPath b c x ↔ 0 < W.factor c x :=
  (h.valid.choose_spec.1.factor_pos_iff ⟨h.range.1,h.range.2.le⟩).symm

lemma iff_dot : ClearPath b c x ↔ 0 < dot (W.tail c (fixedV v)) x := by
  obtain ⟨ε,hv,hv'⟩ := h.valid
  constructor
  · intro ha
    exact mul_pos h.pos (hv.derivative_pos h.range h.reg.height h.reg.inlet h.reg.outlet
      h.reg.positive h.reg.law ha)
  intro hp
  by_contra ha
  have he := hv.vanishes h.range ha (fixedV v)
  have hl : IsLocalMin (fun t => W.tail c (fixedV v) (x.1,t)) x.2 := by
    have ht : ContinuousAt (fun t => x.1.m*t) x.2 := by fun_prop
    filter_upwards [ht.eventually (Ioo_mem_nhds h.range.1 h.range.2)] with t ht'
    change W.tail c (fixedV v) (x.1,x.2) ≤ W.tail c (fixedV v) (x.1,t)
    rw [he]
    by_cases hh : allowed b c x.1 (x.1.m*t) 1
    · exact (hv.physical ht' (V := fixedV v) hv' hh).2.le
    exact (hv.vanishes ht' hh (fixedV v)).symm.le
  exact (pos_of_mul_pos_right hp h.pos.le).ne' hl.deriv_eq_zero

lemma J_exact (d : ℝ) (ho : ClearPath b c x) :
    W.J c d (fixedV v) x = d*b.cost c x.1 (x.1.m*x.2) 1 -
      d*logUnit W c v x + d*Real.log (b.speedIn c x) := by
  obtain ⟨ε,hv,hv'⟩ := h.valid
  have hp := Chart.entry_pos hv.ready.ratio h.range ho
  have he := hv.dot_tail h.range h.reg.height h.reg.inlet h.reg.outlet hp
  have hL := h.reg.law
  have hF := h.reg.positive
  have hU := mul_pos (mul_pos hF hv'.1) hL
  have eq : dot (W.tail c (fixedV v)) x =
      (Saddle.lastD (b.finish c) (W.target c (fixedV v) x)*v*b.L c (fixedV v) x) *
        Real.exp (-b.cost c x.1 (x.1.m*x.2) 1)/b.speedIn c x := by
    rw [he,Weight.through,hv.open_factor ⟨h.range.1,h.range.2.le⟩ ho,fixedV]
    ring
  rw [Weight.J,eq,Real.log_div (mul_pos hU (Real.exp_pos _)).ne' hp.ne',
    Real.log_mul hU.ne' (Real.exp_pos _).ne',Real.log_exp,logUnit]
  ring

lemma J_diff (d : ℝ) (ho : ClearPath b c x) :
    DifferentiableAt ℝ (W.J c d (fixedV v)) x :=
  by
    have hd := dot_c (n := n+1) h.smooth
    exact ((hd.differentiableAt (by simp)).log (h.iff_dot.mp ho).ne').const_mul (-d)

end Inlet
end CrossZero.Cusp
