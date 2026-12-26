module

public import CrossZero.Reciprocal

@[expose] public section

/-! Smooth extension and sign of the reciprocal on the whole
entrance box, independent of the existence of a passage. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Horizontal.Weight
open Saddle
variable {n N : ℕ} {K : Set BasePoint} {b : Chart K (n+1)} {c d y a k : ℝ}
  {p : Settings} {V : Foot → ℝ} (w : Weight b N)

lemma denominator_c (h : 0 < w.normValue c p) (hp : p.m+1 ≠ 0)
    (hy : 0 ≤ y) (hr : w.Regular c V (p,y)) :
    ContDiffAt ℝ n (w.denominator c V) (p,y) := by
  have ht := w.target_c h hp hy hr.inlet
  have hf := lastD_smooth hr.outlet
  have hg := (lastD_smooth hf).comp (p,y) (f := w.target c V)
    (ht.of_le (by exact_mod_cast (show n ≤ n+1+1 by omega)))
  have hF := hf.comp (p,y) (f := w.target c V) (ht.of_le (by simp))
  have hL := b.L_c c hy hr.height hr.inlet
  have hl := hL.of_le (show (n:ℕ∞ω) ≤ ↑(n+1:ℕ) by simp)
  have hP := (b.speedIn_c c hy (p := p)).of_le (show ((n+1:ℕ):ℕ∞ω) ≤ ↑(n+1+3:ℕ) by
    exact_mod_cast (show n+1 ≤ n+1+3 by omega))
  have hu : ContDiffAt ℝ n (w.through c V) (p,y) := ht.snd.of_le (by exact_mod_cast (show n ≤ n+1+1 by omega))
  unfold denominator slopeDen
  exact ((hl.sub (dot_c hP)).add (((hP.of_le (by simp)).mul (dot_c hL)).div hl hr.law.ne')).add
    (((hl.mul hu).mul hg).div (hF.of_le (by simp)) hr.positive.ne')

lemma denominator_near (hN : 0 < N) (e : Exit b c (atLimit a k))
    (h : 0 < w.normValue c (atLimit a k)) (hy : 0 ≤ y)
    (hv : 0 < V (atLimit a k,y)) (hV : ContDiffAt ℝ (n+2:ℕ) V (atLimit a k,y)) :
    ∀ᶠ x in 𝓝 (atLimit a k,y), w.Regular c V x ∧ 0 < w.denominator c V x ∧
      ContDiffAt ℝ n (w.denominator c V) x := by
  have hr := w.regular_base hN e h hy hv hV
  have hd := w.denominator_c h (by simp) hy hr.self_of_nhds
  exact hr.and ((hd.continuousAt.eventually (lt_mem_nhds
    (by rw [w.denominator_base hN];norm_num))).and (hd.eventually (by simp)))

lemma reciprocal_c (h : 0 < w.normValue c p) (hp : p.m+1 ≠ 0)
    (hy : 0 ≤ y) (hr : w.Regular c V (p,y)) (hd : 0 < w.denominator c V (p,y)) (d : ℝ) :
    ContDiffAt ℝ n (w.reciprocal c d V) (p,y) :=
  (((b.speedIn_c c hy).of_le (by exact_mod_cast (show n ≤ n+1+3 by omega))).div_const d).div (w.denominator_c h hp hy hr) hd.ne'

lemma reciprocal_sign (hd : 0 < d) (he : 0 < w.denominator c V (p,y)) :
    (0 < w.reciprocal c d V (p,y) ↔ 0 < b.speedIn c (p,y)) ∧
    (w.reciprocal c d V (p,y) = 0 ↔ b.speedIn c (p,y) = 0) := by
  simp only [reciprocal,div_pos_iff_of_pos_right he,div_pos_iff_of_pos_right hd,
    div_eq_zero_iff,he.ne',hd.ne',or_false,and_self]

end CrossZero.Horizontal.Weight
