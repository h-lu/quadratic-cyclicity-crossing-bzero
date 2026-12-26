module

public import CrossZero.CuspProbe

@[expose] public section

/-! For nonnegative B one side is automatically open. For negative B
the speed divided by abscissa is strictly increasing, so an obstruction
can be excluded by checking a single smaller positive foot. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Cusp
open Horizontal UpperArc Realization
variable {K : Set BasePoint} {N n : ℕ} {b : Chart K (n+1)} {W : Weight b (N+1)}
  {p : Settings} {c a k v r θ t y l : ℝ} {z : Zoom} {x : Foot}
  {ι : Type*} {F : Filter ι} {Z : ι → Zoom} {T : ι → ℝ}
variable {U : Ultrafilter Record} {V : Record → Ultrafilter Record}
  {w : Record} {I : Filter Record} {A : Record → Zoom} {M : ℝ}

variable {u : ℝ}

lemma Mild.positive (h : Mild b c p) (hg : 0 ≤ p.g) (hb : p.b ≤ 0)
    (hu : u ∈ Ioc (0:ℝ) 1) : 0 < b.full c p u := by
  have ht := (abs_lt.mp (h u hu).1).1
  have hs : 0 < 1+p.δ*b.pureCorrection c (ray p u) := by linarith
  rw [Chart.full,quadratic]
  linarith only [hg,mul_nonpos_of_nonpos_of_nonneg hb hu.1.le,
    mul_pos (sq_pos_of_pos hu.1) hs]

lemma Mild.strict (h : Mild b c p) (hm : 0 < p.m) (hg : p.g ≤ 0) :
    StrictMonoOn (fun t => b.full c p t/t) (Ioc 0 1) := by
  have hd (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) := (full_slope b c hm ht.1).div
    (hasDerivAt_id' t) ht.1.ne'
  apply strictMonoOn_of_deriv_pos (convex_Ioc _ _)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
  intro t ht
  have hu := interior_subset ht
  obtain ⟨hi,hj⟩ := h t hu
  have hp : 0 < 1+p.δ*b.pureCorrection c (ray p t)+radial b c (ray p t) := by
    linarith [(abs_lt.mp hi).1,(abs_lt.mp hj).1]
  change 0 < deriv (b.full c p / (fun t => t)) t
  rw [(hd t hu).deriv]
  apply div_pos _ (sq_pos_of_pos hu.1)
  rw [slopeError,Chart.full,quadratic]
  linarith only [hg,mul_pos (sq_pos_of_pos hu.1) hp]

lemma speedIn_full (b : Chart K (n+1)) (c : ℝ) (hm : 0 < p.m) (hy : 0 < y) :
    b.speedIn c (p,y) = c^2*b.full c p (p.m*y) := by
  rw [Chart.speedIn,foot_eq hm,b.pi_full c (add_pos hm (mul_pos hm hy)).ne']

lemma Mild.clear (h : Mild b c p) (hc : 0 < c) (hm : 0 < p.m) (hy : 0 < y)
    (hg : 0 ≤ p.g) (hb : p.b ≤ 0) : ClearPath b c (p,y) := by
  intro u hu
  have hu' : u ∈ Ioc (0:ℝ) 1 := ⟨(mul_pos hm hy).trans_le hu.1,hu.2⟩
  rw [speed b c (add_pos hm hu'.1).ne']
  exact mul_pos hu'.1 (mul_pos (sq_pos_of_pos hc) (h.positive hg hb hu'))

lemma Mild.past (h : Mild b c p) (hc : 0 < c) (hm : 0 < p.m) (hg : p.g ≤ 0)
    (hl : 0 < l) (hly : l < y) (hs : 0 ≤ b.speedIn c (p,l)) :
    ClearPath b c (p,y) := by
  intro u hu
  have h₀ := mul_pos hm hl
  have ht : p.m*l < u := (mul_lt_mul_of_pos_left hly hm).trans_le hu.1
  have hu' := h₀.trans ht
  have he := h.strict hm hg ⟨h₀,ht.le.trans hu.2⟩ ⟨hu',hu.2⟩ ht
  rw [speedIn_full b c hm hl] at hs
  have hp := (div_nonneg (nonneg_of_mul_nonneg_right hs (sq_pos_of_pos hc)) h₀.le).trans_lt he
  rw [speed b c (add_pos hm hu').ne']
  exact mul_pos hu' (mul_pos (sq_pos_of_pos hc) ((div_pos_iff_of_pos_right hu').mp hp))

lemma Mild.force (h : Mild b c p) (hc : 0 < c) (hm : 0 < p.m) (hg : 0 ≤ p.g)
    (hy : 0 < y) (hr : p.m*y ≤ 1) (hs : b.speedIn c (p,y) = 0) : 0 < p.b := by
  by_contra! hn
  rw [speedIn_full b c hm hy] at hs
  exact (mul_pos (sq_pos_of_pos hc) (h.positive hg hn ⟨mul_pos hm hy,hr⟩)).ne' hs

end CrossZero.Cusp
