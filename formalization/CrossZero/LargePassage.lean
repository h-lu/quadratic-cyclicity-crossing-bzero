module

public import CrossZero.LargeLogs

@[expose] public section

/-! The large-scale estimates and genuine plane passage in one statement. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Horizontal
variable {n N : ℕ} {K : Set BasePoint} {c y r ε v M : ℝ} {p : Settings}

namespace Weight
variable {b : Chart K n} (w : Weight b N)

structure LargePassage (c v C ε : ℝ) (x : Zoom) : Prop where
  interior : (zoom x).1.m*x.2.2 ∈ Ioo (0:ℝ) 1
  valid : w.Valid c (zoom x).1 ε
  regular : w.Regular c (fixedV v) (zoom x)
  domain : allowed b c (zoom x).1 ((zoom x).1.m*x.2.2) 1
  reaches : Reaches (x.2.1.actual (c*x.1)).field (initialPoint b c v x) Bottom
  height : q (bottomHit ((x.2.1.actual (c*x.1)).field,initialPoint b c v x)).2 =
    b.floor c (zoom x).1+w.tail c (fixedV v) (zoom x)
  positive : 0 < w.tail c (fixedV v) (zoom x)
  value : |w.adjustedValue c v x-w.largeValue c (fixedV v) x| ≤ C * |x.2.1.δ|
  slope : |w.adjustedSlope c v x-w.largeSlope c (fixedV v) x| ≤ C * |x.2.1.δ|

lemma large_near {b : Chart (outer M) n} (w : Weight b N)
    (hn : 0 < n) (hN : 0 < N) (hM : 1 ≤ M) (h0 : ‖atLimit p.a p.k‖ < M)
    (hd : p.δ = 0) (hm : p.m = 0) (hb : |p.b| < 2) (hy : 0 ≤ y) (e : Exit b c (atLimit p.a p.k))
    (h : 0 < w.normValue c (atLimit p.a p.k))
    (hw : ∀ᶠ z in 𝓝 (atLimit p.a p.k), 0 < z.m → w.Valid c z ε)
    (hv : v ∈ Ioc (0:ℝ) ε) :
    ∃ C > 0, ∀ᶠ x in 𝓝 ((0:ℝ),p,y), LargePositive x →
      w.LargePassage c v C ε x := by
  obtain ⟨C,hC,hf⟩ := b.large_near e.scale hM h0 hd hm hb y
  have hr := w.regular_base hN e h hy (V := fixedV v) hv.1 contDiffAt_const
  have hg := (w.factors_smooth hn hN e h hy hr.self_of_nhds).1
  have ht : Tendsto zoom (𝓝 (0,p,y)) (𝓝 (atLimit p.a p.k,y)) := by
    rw [← zoom_zero hd]
    exact (zoom_c (s := 1)).continuous.continuousAt
  refine ⟨C,hC,?_⟩
  filter_upwards [hf,ht.eventually hr,ht.eventually (continuousAt_fst.eventually hw),
    ht.eventually (hg.2.continuousAt.eventually (lt_mem_nhds hg.1))] with x hf' hr' hw' hv' hh
  obtain ⟨hl,ha,he⟩ := hf' hh
  rcases x with ⟨r,z,t⟩
  obtain ⟨h₁,h₂,h₃,_⟩ := hh
  have hw'' : w.Valid c (z.stretch r) ε := hw' (mul_pos h₁ h₂)
  obtain ⟨hu,hv0⟩ := w.large_actual e.scale h₁ h₃ hw'' hl ha hr' hv'
  rw [largeEntry_eq] at hl ha
  have hl' : (z.stretch r).m*t ∈ Ioo (0:ℝ) 1 := hl
  have ha' : allowed b c (z.stretch r) ((z.stretch r).m*t) 1 := ha
  obtain ⟨ht',hv''⟩ := hw''.physical (V := fixedV v) hl' hv ha'
  refine ⟨hl',hw'',hr',ha',?_,?_,hv'',?_,?_⟩
  · change Reaches (z.actual (c*r)).field _ _
    rw [← Settings.stretch_real]
    exact (hw''.ready.first hl' hv).mpr ha'
  · change q (bottomHit ((z.actual (c*r)).field,_)).2 = _
    rw [← Settings.stretch_real]
    exact ht'
  · rw [hu]
    exact he
  · rw [hv0]
    exact he

end Weight
end CrossZero.Horizontal
