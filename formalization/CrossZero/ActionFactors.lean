module

public import CrossZero.FiniteAction

@[expose] public section

/-! Before taking logs, separate the smooth positive factors
of the tail and of its Euler derivative from the common exponential. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Horizontal.Weight
open Saddle
variable {n N : ℕ} {K : Set BasePoint} {b : Chart K n} {c y d ε : ℝ}
  {p : Settings} {V : Foot → ℝ} (w : Weight b N)

def valueFactor (c : ℝ) (V : Foot → ℝ) (x : Foot) :=
  V x*b.tailFactor c (w.target c V x)

def slopeFactor (c : ℝ) (V : Foot → ℝ) (x : Foot) :=
  V x*lastD (b.finish c) (w.target c V x)*b.L c V x

def valueAction (c d : ℝ) (V : Foot → ℝ) (x : Foot) :=
  -d*Real.log (w.tail c V x)

lemma factors_smooth (hn : 0 < n) (hN : 0 < N) (e : Exit b c p) (h : 0 < w.normValue c p)
    (hy : 0 ≤ y) (hr : w.Regular c V (p,y)) :
    (0 < w.valueFactor c V (p,y) ∧ ContDiffAt ℝ n (w.valueFactor c V) (p,y)) ∧
    (0 < w.slopeFactor c V (p,y) ∧ ContDiffAt ℝ n (w.slopeFactor c V) (p,y)) := by
  have ht := (w.target_c h (by rw [e.plus];norm_num) hy hr.inlet).of_le
    (show (n:ℕ∞ω) ≤ ↑(n+1:ℕ) by simp)
  have hs : 0 < b.tailFactor c (w.target c V (p,y)) ∧
      ContDiffAt ℝ n (b.tailFactor c) (w.target c V (p,y)) := by
    rw [w.target_base hN e]
    exact ⟨e.tail_positive,(e.tail_near hn).self_of_nhds.2.1⟩
  have hv := hr.inlet.of_le (show (n:ℕ∞ω) ≤ ↑(n+1:ℕ) by simp)
  exact ⟨⟨mul_pos hr.height hs.1,hv.mul (hs.2.comp (p,y) (f := w.target c V) ht)⟩,
    ⟨mul_pos (mul_pos hr.height hr.positive) hr.law,
      (hv.mul ((lastD_smooth hr.outlet).comp (p,y) (f := w.target c V) ht)).mul
        (b.L_c c hy hr.height hr.inlet)⟩⟩

namespace Valid
variable {w : Weight b N} (h : w.Valid c p ε)
include h

lemma value_expr (hy : p.m*y ∈ Ioo (0:ℝ) 1) (ha : allowed b c p (p.m*y) 1)
    (V : Foot → ℝ) :
    w.tail c V (p,y) = w.valueFactor c V (p,y)*Real.exp (-b.cost c p (p.m*y) 1) := by
  rw [w.tail_identity,through,h.open_factor ⟨hy.1,hy.2.le⟩ ha,valueFactor]
  ring

lemma slope_expr (hy : p.m*y ∈ Ioo (0:ℝ) 1) (ha : allowed b c p (p.m*y) 1)
    (hr : w.Regular c V (p,y)) :
    dot (w.tail c V) (p,y) =
      w.slopeFactor c V (p,y)*Real.exp (-b.cost c p (p.m*y) 1)/b.speedIn c (p,y) := by
  have hp := Chart.entry_pos h.ready.ratio hy ha
  rw [h.dot_tail hy hr.height hr.inlet hr.outlet hp,through,
    h.open_factor ⟨hy.1,hy.2.le⟩ ha,slopeFactor]
  ring

lemma value_log (hy : p.m*y ∈ Ioo (0:ℝ) 1) (ha : allowed b c p (p.m*y) 1)
    (hv : 0 < w.valueFactor c V (p,y)) (d : ℝ) :
    w.valueAction c d V (p,y) = d*b.cost c p (p.m*y) 1-d*Real.log (w.valueFactor c V (p,y)) := by
  rw [valueAction,h.value_expr hy ha,Real.log_mul hv.ne' (Real.exp_pos _).ne',Real.log_exp]
  ring

lemma slope_log (hy : p.m*y ∈ Ioo (0:ℝ) 1) (ha : allowed b c p (p.m*y) 1)
    (hr : w.Regular c V (p,y)) (d : ℝ) :
    w.J c d V (p,y) = d*b.cost c p (p.m*y) 1-d*Real.log (w.slopeFactor c V (p,y))
      + d*Real.log (b.speedIn c (p,y)) := by
  have hs : 0 < w.slopeFactor c V (p,y) :=
    mul_pos (mul_pos hr.height hr.positive) hr.law
  rw [J,h.slope_expr hy ha hr,Real.log_div (mul_pos hs (Real.exp_pos _)).ne'
    (Chart.entry_pos h.ready.ratio hy ha).ne',Real.log_mul hs.ne' (Real.exp_pos _).ne',Real.log_exp]
  ring

end Valid
end CrossZero.Horizontal.Weight
