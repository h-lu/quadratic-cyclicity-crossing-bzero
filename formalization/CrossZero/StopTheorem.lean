module

public import CrossZero.StopLogs

@[expose] public section

/-! Actual logarithm divergence without assumptions on the order
of a limiting root. The required local facts hold at all feet,
including the boundary of the domain. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Horizontal
variable {n N : ℕ} {K : Set BasePoint} {c v r y ε a : ℝ} {p : Settings} {b : Chart K n}

lemma Chart.exit_pos (b : Chart K n) (hc : 0 < c) (a k : ℝ) :
    0 < b.exitSpeed c (atLimit a k) := by
  simpa only [Chart.heightSpeed,one_mul,Chart.exitSpeed] using b.limit_speed hc zero_lt_one a k

lemma Chart.exit_c (b : Chart K n) (c a k : ℝ) :
    ContinuousAt (b.exitSpeed c) (atLimit a k) :=
  b.pi_c.continuous.continuousAt.comp (f := fun z => (c,ray z 1))
    (continuousAt_const.prodMk ((ray_c (r := 1) (by simp)).continuousAt))

namespace Weight
variable (w : Weight b N)

structure Near (c v ε : ℝ) (p : Settings) (y : ℝ) : Prop where
  bound : b.Slow c
  value : ContinuousAt (w.adjustV c v) (0,p,y)
  slope : ContinuousAt (w.adjustJ c v) (0,p,y)
  physical : ∀ᶠ x in 𝓝 ((0:ℝ),p,y), b.OpenPath c x → w.Physical c v ε x

lemma near (hn : 0 < n) (hN : 0 < N) (hd : p.δ = 0) (hy : 0 ≤ y)
    (e : Exit b c (atLimit p.a p.k)) (hb : b.Slow c)
    (h : 0 < w.normValue c (atLimit p.a p.k))
    (hw : ∀ᶠ z in 𝓝 (atLimit p.a p.k), 0 < z.m → w.Valid c z ε)
    (hv : 0 < v) : w.Near c v ε p y := by
  have hr := w.regular_base hN e h hy (V := fixedV v) hv contDiffAt_const
  obtain ⟨⟨hv',hv''⟩,⟨hj,hj'⟩⟩ := w.factors_smooth hn hN e h hy hr.self_of_nhds
  have ht : Tendsto zoom (𝓝 (0,p,y)) (𝓝 (atLimit p.a p.k,y)) := by
    rw [← zoom_zero hd]
    exact (zoom_c (s := 1)).continuous.continuousAt
  have h₁ := (hv''.continuousAt.log hv'.ne').tendsto.comp ht
  have h₂ := (hj'.continuousAt.log hj.ne').tendsto.comp ht
  have h₃ := ((b.exit_c c p.a p.k).log (b.exit_pos e.scale _ _).ne').tendsto.comp
    (continuousAt_fst.tendsto.comp ht)
  have hc : ContinuousAt (fun x : Zoom => (c*x.1)^2) (0,p,y) := by fun_prop
  have he : ContinuousAt largeEntry (0,p,y) := by unfold largeEntry Settings.m;fun_prop
  refine ⟨hb,?_,?_,?_⟩
  · rw [← zoom_zero hd] at h₁
    exact hc.neg.mul h₁
  · rw [← zoom_zero hd] at h₂
    have ha : atLimit p.a p.k = (zoom (0,p,y)).1 := by rw [zoom_zero hd]
    rw [ha] at h₃
    exact hc.mul (h₃.sub h₂)
  filter_upwards [ht.eventually hr,ht.eventually (continuousAt_fst.eventually hw),
    ht.eventually (hv''.continuousAt.eventually (lt_mem_nhds hv')),
    he.eventually (gt_mem_nhds (by simp [largeEntry] : largeEntry (0,p,y) < 1))]
    with x h₀ h₄ h₅ h₆ hx
  exact ⟨hx,h₆,h₄ (mul_pos hx.1 hx.2.1),h₀,h₅⟩

lemma Near.diverges {w : Weight b N} (hw : w.Near c v ε p y)
    {α : Type*} {F : Filter α} {R Y : α → ℝ} {q : α → Settings}
    (ha : 0 < a) (hza : p.m*y ≤ a) (hm : 0 ≤ p.m) (hz : quadratic p a = 0)
    (hr : Tendsto R F (𝓝 0)) (hq : Tendsto q F (𝓝 p)) (hY : Tendsto Y F (𝓝 y))
    (hs : ∀ᶠ i in F, b.OpenPath c (R i,q i,Y i)) :
    Tendsto (fun i => w.costValue c v (R i,q i,Y i)) F atTop ∧
    Tendsto (fun i => w.costSlope c v (R i,q i,Y i)) F atTop := by
  have ht := hr.prodMk_nhds (hq.prodMk_nhds hY)
  have hh : ∀ᶠ i in F, w.Physical c v ε (R i,q i,Y i) := hs.mp (ht.eventually hw.physical)
  have h₀ : Tendsto (fun i => (q i).m * Y i) F (𝓝 (p.m*y)) :=
    (((show Continuous Settings.m by unfold Settings.m;fun_prop).tendsto _).comp hq).mul hY
  have h₁ : Tendsto (fun i => b.total c (R i,q i,Y i)) F atTop := by
    refine Chart.cost_diverges (b := b) (c := c) (ε := ε) ha hza hm hz hr hq h₀ ?_
    filter_upwards [hh] with i hi
    exact ⟨hi.path.1,mul_pos hi.path.2.1 hi.path.2.2.1,hi.valid.ready.toStrip,hi.path.2.2.2⟩
  exact ⟨(h₁.atTop_add (hw.value.tendsto.comp ht)).congr' (hh.mono fun i hi => hi.value.symm),
    tendsto_atTop_mono' F (hh.mono fun i hi => hi.slope hw.bound)
      ((h₁.atTop_div_const (by norm_num : (0:ℝ) < 2)).atTop_add (hw.slope.tendsto.comp ht))⟩

end Weight

theorem stop_near (p : Settings) (hd : p.δ = 0) (n N : ℕ) :
    ∃ M : ℝ, ∃ b : Chart (outer M) (n+1), ∃ w : Weight b (N+1),
      ∀ᶠ c in 𝓝[>] (0:ℝ), ∃ ε > 0, ∀ v ∈ Ioc (0:ℝ) ε,
        ∀ y ≥ 0, w.Near c v ε p y := by
  let M := ‖atLimit p.a p.k‖+1
  have h0 : ‖atLimit p.a p.k‖ < M := lt_add_one _
  have hM : 1 ≤ M := by unfold M;linarith [norm_nonneg (atLimit p.a p.k)]
  have hk : IsCompact (outer M) := isCompact_closedBall _ _
  obtain ⟨b⟩ := chart hk (n+1)
  obtain ⟨w⟩ := weight b hk (N+1)
  refine ⟨M,b,w,?_⟩
  filter_upwards [w.valid (Nat.succ_pos _) hM h0,(b.slow hk).filter_mono nhdsWithin_le_nhds] with c hc hb
  obtain ⟨e,h,ε,hε,hw⟩ := hc
  exact ⟨ε,hε,fun v hv y hy => w.near (Nat.succ_pos _) (Nat.succ_pos _) hd hy e hb h hw hv.1⟩

end CrossZero.Horizontal
