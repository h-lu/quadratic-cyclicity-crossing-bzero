module

public import CrossZero.FiniteLogs

@[expose] public section

/-! Ordinary finite entrances. Choose the entry normal coordinate
itself constant and positive. This removes any assumptions on an
unconstructed section map and gives plane initial values explicitly. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Horizontal
variable {n N : ℕ} {K : Set BasePoint} {c y r ε v M : ℝ} {p : Settings}

def fixedV (v : ℝ) (_ : Foot) := v

namespace Weight
variable {b : Chart K n} (w : Weight b N)

def initialPoint (b : Chart K n) (c v : ℝ) (x : Zoom) :=
  b.read c (zoom x).1 ((zoom x).1.m*x.2.2) v

def costValue (c v : ℝ) (x : Zoom) := w.valueAction c ((c*x.1)^2) (fixedV v) (zoom x)
def costSlope (c v : ℝ) (x : Zoom) := w.J c ((c*x.1)^2) (fixedV v) (zoom x)

structure OrdinaryPassage (c v C ε : ℝ) (x : Zoom) : Prop where
  interior : (zoom x).1.m*x.2.2 ∈ Ioo (0:ℝ) 1
  valid : w.Valid c (zoom x).1 ε
  regular : w.Regular c (fixedV v) (zoom x)
  domain : allowed b c (zoom x).1 ((zoom x).1.m*x.2.2) 1
  reaches : Reaches (x.2.1.actual (c*x.1)).field (initialPoint b c v x) Bottom
  height : q (bottomHit ((x.2.1.actual (c*x.1)).field,initialPoint b c v x)).2 =
    b.floor c (zoom x).1+w.tail c (fixedV v) (zoom x)
  positive : 0 < w.tail c (fixedV v) (zoom x)
  value : |w.costValue c v x-(w.finiteValue c (fixedV v) x+commonLog c x.1)| ≤ C * |x.2.1.δ|
  slope : |w.costSlope c v x-(w.finiteSlope c (fixedV v) x+commonSlope c x.1)| ≤ C * |x.2.1.δ|

lemma ordinary_near {b : Chart (outer M) n} (w : Weight b N)
    (hn : 0 < n) (hN : 0 < N) (hM : 1 ≤ M) (h0 : ‖atLimit p.a p.k‖ < M)
    (hd : p.δ = 0) (ho : Ordinary p y) (e : Exit b c (atLimit p.a p.k))
    (h : 0 < w.normValue c (atLimit p.a p.k))
    (hw : ∀ᶠ z in 𝓝 (atLimit p.a p.k), 0 < z.m → w.Valid c z ε)
    (hv : v ∈ Ioc (0:ℝ) ε) :
    ∃ C > 0, ∀ᶠ x in 𝓝 ((0:ℝ),p,y), 0 < x.1 → x.2.1.m = 1 →
      w.OrdinaryPassage c v C ε x := by
  obtain ⟨C,hC,hf⟩ := b.finite_near e.scale hM h0 hd ho
  have hr := w.regular_base hN e h ho.1.le (V := fixedV v) hv.1 contDiffAt_const
  have hg := (w.factors_smooth hn hN e h ho.1.le hr.self_of_nhds).1
  have ht : Tendsto zoom (𝓝 (0,p,y)) (𝓝 (atLimit p.a p.k,y)) := by
    rw [← zoom_zero hd]
    exact (zoom_c (s := 1)).continuous.continuousAt
  refine ⟨C,hC,?_⟩
  filter_upwards [hf,ht.eventually hr,ht.eventually (continuousAt_fst.eventually hw),
    ht.eventually (hg.2.continuousAt.eventually (lt_mem_nhds hg.1))] with x hf' hr' hw' hv' h₁ hm
  obtain ⟨hl,ha,he⟩ := hf' h₁ hm
  rcases x with ⟨r,z,t⟩
  have h₂ : (z.stretch r).m = r := by simp [show z.m = 1 from hm]
  have hh : w.Valid c (z.stretch r) ε := hw' (by change 0 < (z.stretch r).m;rw [h₂];exact h₁)
  have hl' : (z.stretch r).m*t ∈ Ioo (0:ℝ) 1 := by rw [h₂];exact hl
  have ha' : allowed b c (z.stretch r) ((z.stretch r).m*t) 1 := by rw [h₂];exact ha
  obtain ⟨h₃,h₄⟩ := w.finite_actual e.scale h₁ hm hh hl ha hr' hv'
  obtain ⟨ht',hv''⟩ := hh.physical (V := fixedV v) hl' hv ha'
  refine ⟨hl',hh,hr',ha',?_,?_,hv'',?_,?_⟩
  · change Reaches (z.actual (c*r)).field _ _
    rw [← Settings.stretch_real]
    exact (hh.ready.first hl' hv).mpr ha'
  · change q (bottomHit ((z.actual (c*r)).field,_)).2 = _
    rw [← Settings.stretch_real]
    exact ht'
  · exact h₃.symm ▸ he
  · exact h₄.symm ▸ he

end Weight
end CrossZero.Horizontal
