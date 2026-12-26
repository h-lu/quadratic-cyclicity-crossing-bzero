module

public import CrossZero.LargeNear

@[expose] public section

/-! Smooth remainders for both logarithms in the large-scale regime. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Horizontal
open Saddle

namespace Weight
variable {n N : ℕ} {K : Set BasePoint} {b : Chart K n} {c y r ε : ℝ}
  {p : Settings} {V : Foot → ℝ} (w : Weight b N)

def largeValue (c : ℝ) (V : Foot → ℝ) (x : Zoom) :=
  largePart c x-(c*x.1)^2*Real.log (w.valueFactor c V (zoom x))

def largeSlope (c : ℝ) (V : Foot → ℝ) (x : Zoom) :=
  largePart c x-(c*x.1)^2*Real.log (w.slopeFactor c V (zoom x))+
    (c*x.1)^2*Real.log (b.scaled c x)

lemma largeValue_zero (c : ℝ) (V : Foot → ℝ) (hm : p.m = 0) (y : ℝ) :
    w.largeValue c V (0,p,y) = angle p := by simp [largeValue,largePart_zero c hm]

lemma largeSlope_zero (c : ℝ) (V : Foot → ℝ) (hm : p.m = 0) (y : ℝ) :
    w.largeSlope c V (0,p,y) = angle p := by simp [largeSlope,largePart_zero c hm]

lemma large_smooth (hn : 0 < n) (hN : 0 < N) (hm : p.m = 0) (hd : p.δ = 0)
    (hg' : p.g = 1) (hb : |p.b| < 2) (hy : 0 ≤ y) (e : Exit b c (atLimit p.a p.k))
    (h : 0 < w.normValue c (atLimit p.a p.k)) (hv : 0 < V (atLimit p.a p.k,y))
    (hV : ContDiffAt ℝ (n+1:ℕ) V (atLimit p.a p.k,y)) :
    ContDiffAt ℝ n (w.largeValue c V) (0,p,y) ∧
      ContDiffAt ℝ n (w.largeSlope c V) (0,p,y) := by
  have h0 := (w.regular_base hN e h hy hv hV).self_of_nhds
  obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := w.factors_smooth hn hN e h hy h0
  rw [← zoom_zero hd] at h₁ h₂ h₃ h₄
  have hl : 0 < b.scaled c (0,p,y) := by
    rw [b.scaled_zero]
    simp [leading,hm,hg']
  have ha : ContDiffAt ℝ n (fun x : Zoom => (c*x.1)^2) (0,p,y) := by fun_prop
  have hf := largePart_c c hm hg' hb hy n
  have hg := (b.scaled_c c hy 0 p).of_le (show (n:ℕ∞ω) ≤ ↑(n+3:ℕ) by simp)
  exact ⟨hf.sub (ha.mul ((h₂.comp _ (f := zoom) zoom_c.contDiffAt).log h₁.ne')),
    (hf.sub (ha.mul ((h₄.comp _ (f := zoom) zoom_c.contDiffAt).log h₃.ne'))).add
      (ha.mul (hg.log hl.ne'))⟩

def adjustedValue (c v : ℝ) (x : Zoom) :=
  w.costValue c v x-largeLog c x.1 x.2.1.m x.2.2

def adjustedSlope (c v : ℝ) (x : Zoom) :=
  w.costSlope c v x-(largeLog c x.1 x.2.1.m x.2.2+(c*x.1)^2*Real.log ((c*x.1)^2))

lemma large_actual {v : ℝ} (hc : 0 < c) (hr : 0 < r) (hy : 0 < y)
    (h : w.Valid c (p.stretch r) ε) (hl : largeEntry (r,p,y) ∈ Ioo (0:ℝ) 1)
    (ha : allowed b c (p.stretch r) (largeEntry (r,p,y)) 1)
    (hs : w.Regular c (fixedV v) (zoom (r,p,y)))
    (hv : 0 < w.valueFactor c (fixedV v) (zoom (r,p,y))) :
    w.adjustedValue c v (r,p,y) - w.largeValue c (fixedV v) (r,p,y) =
        (c*r)^2*b.cost c (p.stretch r) (largeEntry (r,p,y)) 1 - largeBase c (r,p,y) ∧
    w.adjustedSlope c v (r,p,y) - w.largeSlope c (fixedV v) (r,p,y) =
        (c*r)^2*b.cost c (p.stretch r) (largeEntry (r,p,y)) 1 - largeBase c (r,p,y) := by
  rw [largeEntry_eq] at hl ha ⊢
  have ht : (p.stretch r).m*y ∈ Ioo (0:ℝ) 1 := hl
  have ha' : allowed b c (p.stretch r) ((p.stretch r).m*y) 1 := ha
  have hπ : 0 < b.speedIn c (zoom (r,p,y)) := Chart.entry_pos h.ready.ratio ht ha'
  have hπ' := hπ
  rw [b.speed_scale _ _ _ hy.le] at hπ'
  have hq := (pos_of_mul_pos_right hπ' (sq_nonneg _)).ne'
  have he : Real.log (b.speedIn c (p.stretch r,y)) =
      Real.log ((c*r)^2)+Real.log (b.scaled c (r,p,y)) := by
    change Real.log (b.speedIn c (zoom (r,p,y))) = _
    rw [b.speed_scale _ _ _ hy.le,Real.log_mul (by positivity) hq]
  dsimp only [adjustedValue,adjustedSlope,costValue,costSlope,largeBase,largeValue,largeSlope,zoom]
  rw [h.value_log ht ha' hv,h.slope_log ht ha' hs,he]
  constructor <;> ring

end Weight
end CrossZero.Horizontal
