module

public import CrossZero.ReciprocalSmooth

@[expose] public section

/-! Identify the extended denominator with the genuine logarithmic
derivative. The identity is only asserted where the passage exists. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Horizontal.Weight.Valid
open Saddle
variable {n N : ℕ} {K : Set BasePoint} {b : Chart K (n+1)} {c d y ε : ℝ}
  {p : Settings} {V : Foot → ℝ} {w : Weight b N} (h : w.Valid c p ε)
include h

set_option maxHeartbeats 600000 in
lemma J_law (d : ℝ) (hy : p.m*y ∈ Ioo (0:ℝ) 1)
    (hr : w.Regular c V (p,y)) (ha : allowed b c p (p.m*y) 1) :
    dot (w.J c d V) (p,y) = -d*w.denominator c V (p,y) / b.speedIn c (p,y) := by
  have hm := h.ready.ratio
  have hy' : 0 ≤ y := (pos_of_mul_pos_right hy.1 hm.le).le
  have hπ := Chart.entry_pos hm hy ha
  have hP := ((b.speedIn_c c hy' (p := p)).of_le (show ((n+1:ℕ):ℕ∞ω) ≤ ↑(n+1+3:ℕ) by
    exact_mod_cast (show n+1 ≤ n+1+3 by omega)))
  have hL := b.L_c c hy' hr.height hr.inlet
  have hw : 0 < w.through c V (p,y) :=
    mul_pos hr.height ((h.factor_pos_iff ⟨hy.1,hy.2.le⟩).mpr ha)
  obtain ⟨u,hu,he⟩ := h.through_law hy hr.height hr.inlet
  let F := fun t => lastD (b.finish c) (p,t)
  have hf : HasDerivAt F (lastD (lastD (b.finish c)) (w.target c V (p,y)))
      (w.through c V (p,y)) := lastD_eq (lastD_smooth hr.outlet)
  obtain ⟨r,h₁,h₂⟩ := log_slope (F := F) (U := fun t => w.through c V (p,t))
    (L := fun t => b.L c V (p,t)) (P := fun t => b.speedIn c (p,t)) (y := y) (d := d)
    hf hu (lastD_eq hL) (lastD_eq hP)
    hr.positive.ne' hw.ne' hr.law.ne' hπ.ne' he
  have ht := (w.target_c h.pos (by linarith) hy' hr.inlet).continuousAt
  have he' : HasDerivAt (fun t => w.J c d V (p,t)) r y := by
    refine h₁.congr_of_eventuallyEq ?_
    have hc : ContinuousAt (fun t => (p,t)) y := continuousAt_const.prodMk continuousAt_id
    have hi : ContinuousAt (fun t => p.m*t) y := continuousAt_const.mul continuousAt_id
    filter_upwards [hi.eventually (Ioo_mem_nhds hy.1 hy.2),
      hc.eventually (hr.inlet.eventually (by simp)),
      hc.eventually (hr.inlet.continuousAt.eventually (lt_mem_nhds hr.height)),
      hc.eventually (ht.eventually (hr.outlet.eventually (by simp))),
      hc.eventually (hP.continuousAt.eventually (lt_mem_nhds hπ))] with t ht' hV hv hF hp
    rw [J,h.dot_tail ht' hv hV hF hp]
    rfl
  have hh : lastD (w.J c d V) (p,y) = r := he'.deriv
  rw [dot,hh]
  exact h₂

lemma reciprocal_eq (d : ℝ) (hy : p.m*y ∈ Ioo (0:ℝ) 1) (hr : w.Regular c V (p,y))
    (ha : allowed b c p (p.m*y) 1) :
    w.reciprocal c d V (p,y) = -1/dot (w.J c d V) (p,y) := by
  rw [h.J_law d hy hr ha,reciprocal]
  simp only [div_eq_mul_inv,inv_neg,mul_inv,inv_inv]
  ring

lemma oriented (hd : 0 < d) (hy : p.m*y ∈ Ioo (0:ℝ) 1) (hr : w.Regular c V (p,y))
    (he : 0 < w.denominator c V (p,y)) (ha : allowed b c p (p.m*y) 1) :
    0 < lastD (w.tail c V) (p,y) ∧ dot (w.J c d V) (p,y) < 0 ∧
    0 < w.reciprocal c d V (p,y) := by
  have hp := Chart.entry_pos h.ready.ratio hy ha
  refine ⟨h.derivative_pos hy hr.height hr.inlet hr.outlet hr.positive hr.law ha,?_,
    ((w.reciprocal_sign hd he).1.mpr hp)⟩
  rw [h.J_law d hy hr ha]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hd) he) hp

end CrossZero.Horizontal.Weight.Valid
