module

public import CrossZero.ActionFactors

@[expose] public section

/-! The two ordinary actions after subtracting terms common to
both sides. Their smooth parts have identical restrictions to r=0. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Horizontal
open Saddle

def commonSlope (c r : ℝ) := commonLog c r + (c*r)^2*Real.log ((c*r)^2)

lemma commonSlope_c (c : ℝ) : Continuous (commonSlope c) :=
  (commonLog_c c).add (Real.continuous_mul_log.comp (f := fun r => (c*r)^2) (by fun_prop))

@[simp] lemma commonLog_zero (c : ℝ) : commonLog c 0 = 0 := by simp [commonLog]
@[simp] lemma commonSlope_zero (c : ℝ) : commonSlope c 0 = 0 := by simp [commonSlope]

namespace Weight
variable {n N : ℕ} {K : Set BasePoint} {b : Chart K n} {c y r ε : ℝ}
  {p : Settings} {V : Foot → ℝ} (w : Weight b N)

def finiteValue (c : ℝ) (V : Foot → ℝ) (x : Zoom) :=
  finitePart c x-(c*x.1)^2*Real.log (w.valueFactor c V (zoom x))

def finiteSlope (c : ℝ) (V : Foot → ℝ) (x : Zoom) :=
  finitePart c x-(c*x.1)^2*Real.log (w.slopeFactor c V (zoom x))+
    (c*x.1)^2*Real.log (b.scaled c x)

@[simp] lemma finiteValue_zero (c : ℝ) (V : Foot → ℝ) (x : Foot) :
    w.finiteValue c V (0,x) = ordinaryValue x := by simp [finiteValue]

@[simp] lemma finiteSlope_zero (c : ℝ) (V : Foot → ℝ) (x : Foot) :
    w.finiteSlope c V (0,x) = ordinaryValue x := by simp [finiteSlope]

lemma finite_smooth (hn : 0 < n) (hN : 0 < N) (hm : p.m = 1) (hd : p.δ = 0)
    (ho : Ordinary p y) (e : Exit b c (atLimit p.a p.k))
    (h : 0 < w.normValue c (atLimit p.a p.k)) (hv : 0 < V (atLimit p.a p.k,y))
    (hV : ContDiffAt ℝ (n+1:ℕ) V (atLimit p.a p.k,y)) :
    ContDiffAt ℝ n (w.finiteValue c V) (0,p,y) ∧
      ContDiffAt ℝ n (w.finiteSlope c V) (0,p,y) := by
  have h0 := (w.regular_base hN e h ho.1.le hv hV).self_of_nhds
  obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := w.factors_smooth hn hN e h ho.1.le h0
  rw [← zoom_zero hd] at h₁ h₂ h₃ h₄
  have hl : 0 < b.scaled c (0,p,y) := by
    rw [b.scaled_zero]
    simpa only [leading,hm,one_mul,quadratic] using ((ordinary_iff p y).mp ho).2 y le_rfl
  have ha : ContDiffAt ℝ n (fun x : Zoom => (c*x.1)^2) (0,p,y) := by fun_prop
  have hf := finitePart_c c ho n
  have hg := (b.scaled_c c ho.1.le 0 p).of_le (show (n:ℕ∞ω) ≤ ↑(n+3:ℕ) by simp)
  exact ⟨hf.sub (ha.mul ((h₂.comp _ (f := zoom) zoom_c.contDiffAt).log h₁.ne')),
    (hf.sub (ha.mul ((h₄.comp _ (f := zoom) zoom_c.contDiffAt).log h₃.ne'))).add
      (ha.mul (hg.log hl.ne'))⟩

lemma finite_actual (hc : 0 < c) (hr : 0 < r) (hm : p.m = 1)
    (h : w.Valid c (p.stretch r) ε) (hl : r*y ∈ Ioo (0:ℝ) 1)
    (ha : allowed b c (p.stretch r) (r*y) 1) (hs : w.Regular c V (zoom (r,p,y)))
    (hv : 0 < w.valueFactor c V (zoom (r,p,y))) :
    w.valueAction c ((c*r)^2) V (zoom (r,p,y)) -
        (w.finiteValue c V (r,p,y)+commonLog c r) =
        (c*r)^2*b.cost c (p.stretch r) (r*y) 1-(finitePart c (r,p,y)+commonLog c r) ∧
    w.J c ((c*r)^2) V (zoom (r,p,y)) -
        (w.finiteSlope c V (r,p,y)+commonSlope c r) =
        (c*r)^2*b.cost c (p.stretch r) (r*y) 1-(finitePart c (r,p,y)+commonLog c r) := by
  have hm' : (p.stretch r).m = r := by simp [hm]
  have hy : 0 < y := pos_of_mul_pos_right hl.1 hr.le
  have ht : (p.stretch r).m*y ∈ Ioo (0:ℝ) 1 := hm'.symm ▸ hl
  have ha' : allowed b c (p.stretch r) ((p.stretch r).m*y) 1 := by rw [hm'];exact ha
  have hπ : 0 < b.speedIn c (zoom (r,p,y)) := Chart.entry_pos h.ready.ratio ht ha'
  have hπ' := hπ
  rw [b.speed_scale _ _ _ hy.le] at hπ'
  have hq := (pos_of_mul_pos_right hπ' (sq_nonneg _)).ne'
  have he : Real.log (b.speedIn c (zoom (r,p,y))) =
      Real.log ((c*r)^2)+Real.log (b.scaled c (r,p,y)) := by
    rw [b.speed_scale _ _ _ hy.le,Real.log_mul (by positivity) hq]
  constructor
  · change w.valueAction c _ V (p.stretch r,y) - _ = _
    rw [h.value_log ht ha' hv,hm',finiteValue]
    dsimp only [zoom]
    ring
  · change w.J c _ V (p.stretch r,y) - _ = _
    rw [h.slope_log ht ha' hs,hm',finiteSlope,commonSlope]
    change Real.log (b.speedIn c (p.stretch r,y)) = _ at he
    rw [he]
    dsimp only [zoom]
    ring

end Weight
end CrossZero.Horizontal
