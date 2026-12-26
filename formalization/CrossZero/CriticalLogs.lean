module

public import CrossZero.CriticalCost

@[expose] public section

/-! At g=1, m=0 the scaled speed is 1 at every bounded foot.
Hence the pole in the middle of the interval contributes in
exactly the same way to both logarithms. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.Horizontal.Weight
variable {n N : ℕ} {K : Set BasePoint} {c v r y ε : ℝ}
  {p : Settings} {b : Chart K n} {w : Weight b N}

def edgeCorrection (w : Weight b N) (c v : ℝ) (x : Zoom) :=
  w.adjustJ c v x + (c*x.1)^2*(Real.log (b.scaled c x)-Real.log (b.exitSpeed c (zoom x).1))

lemma Physical.adjusted_eq (h : w.Physical c v ε (r,p,y)) :
    w.adjustedValue c v (r,p,y) = b.adjusted c (r,p,y)+w.adjustV c v (r,p,y) ∧
    w.adjustedSlope c v (r,p,y) = b.adjusted c (r,p,y)+w.edgeCorrection c v (r,p,y) := by
  constructor
  · rw [adjustedValue,h.value,Chart.adjusted]
    ring
  have hp : 0 < b.speedIn c (zoom (r,p,y)) := Chart.entry_pos h.valid.ready.ratio h.entry h.allowed'
  have he := b.speed_scale c r p h.path.2.2.1.le
  have hq : 0 < b.scaled c (r,p,y) :=
    pos_of_mul_pos_right (he ▸ hp : 0 < (c*r)^2*b.scaled c (r,p,y)) (sq_nonneg _)
  have hc := h.valid.ready.scale
  have hr : 0 < r := h.path.1
  have hh := h.valid.slope_log h.entry h.allowed' h.regular ((c*r)^2)
  change w.costSlope c v (r,p,y) = (c*r)^2*b.cost c (zoom (r,p,y)).1
    ((zoom (r,p,y)).1.m*y) 1 - (c*r)^2*Real.log (w.slopeFactor c (fixedV v) (zoom (r,p,y)))+
      (c*r)^2*Real.log (b.speedIn c (zoom (r,p,y))) at hh
  rw [adjustedSlope,hh,he,Real.log_mul (by positivity) hq.ne',Chart.adjusted,Chart.total,
    largeEntry_eq,edgeCorrection,adjustJ]
  dsimp only
  ring

lemma Near.edge_c (h : w.Near c v ε p y) (hc : 0 < c) (hm : p.m = 0) (hg : p.g = 1)
    (hd : p.δ = 0) (hy : 0 ≤ y) : ContinuousAt (w.edgeCorrection c v) (0,p,y) := by
  have hp : b.scaled c (0,p,y) ≠ 0 := by simp [leading,hm,hg]
  have hh := (b.scaled_c c hy 0 p).continuousAt.log hp
  have ht : Tendsto zoom (𝓝 (0,p,y)) (𝓝 (atLimit p.a p.k,y)) := by
    rw [← zoom_zero hd]
    exact (zoom_c (s := 1)).continuous.continuousAt
  have h₃ := ((b.exit_c c p.a p.k).log (b.exit_pos hc _ _).ne').tendsto.comp
    (continuousAt_fst.tendsto.comp ht)
  have ha : atLimit p.a p.k = (zoom (0,p,y)).1 := by rw [zoom_zero hd]
  rw [ha] at h₃
  exact h.slope.add (((continuousAt_const.mul continuousAt_fst).pow 2).mul (hh.sub h₃))

lemma Near.compare (h : w.Near c v ε p y) (hc : 0 < c) (hK : IsCompact K)
    (hm : p.m = 0) (hd : p.δ = 0) :
    ∀ᶠ x in 𝓝 ((0:ℝ),p,y), b.OpenPath c x →
      w.Physical c v ε x ∧ b.Sandwich c x.1 x.2.1 := by
  obtain ⟨d,hd',hs⟩ := b.sandwich hK hc
  have h₁ : ContinuousAt (fun x : Zoom => x.2.1.m) (0,p,y) := by unfold Settings.m;fun_prop
  have h₂ : ContinuousAt (fun x : Zoom => |x.2.1.δ|) (0,p,y) := by unfold Settings.δ;fun_prop
  filter_upwards [h.physical,h₁.eventually (gt_mem_nhds (by simp [hm] : p.m < 1)),
    h₂.eventually (gt_mem_nhds (by simpa [hd] using hd' : |p.δ| < d))]
    with x hx h₃ h₄ ho
  exact ⟨hx ho,hs _ _ ho.1 ⟨ho.2.1,h₃.le⟩ h₄.le (hx ho).valid.box⟩

end CrossZero.Horizontal.Weight
