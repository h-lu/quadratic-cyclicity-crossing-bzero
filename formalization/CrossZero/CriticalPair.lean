module

public import CrossZero.CriticalLimits

@[expose] public section

/-! At the positive critical value of the paper's barred coefficient,
the right minus left differences diverge after retaining the exact
foot logarithm. At the negative value interchange the two sides. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.Horizontal
variable {n N : ℕ} {K L : Set BasePoint} {c v y z ε δ : ℝ} {p : Settings}
  {b : Chart K n} {d : Chart L n} {w : Weight b N} {u : Weight d N}
  {α : Type*} {F : Filter α} {r Y Z : α → ℝ} {q : α → Settings}

lemma subtract_bounded {f g : α → ℝ} {A : ℝ} (hf : Tendsto f F atTop)
    (hg : ∀ᶠ i in F, g i ≤ A) : Tendsto (fun i => f i-g i) F atTop := by
  refine tendsto_atTop.2 fun M => ?_
  filter_upwards [hf.eventually (eventually_ge_atTop (M+A)),hg] with i h₁ h₂
  linarith

lemma Weight.Near.critical_pair (hw : w.Near c v ε p y) (hu : u.Near c v δ p.flip z)
    (hc : 0 < c) (hK : IsCompact K) (hL : IsCompact L)
    (hm : p.m = 0) (hd : p.δ = 0) (hg : p.g = 1) (hb : p.b = -2)
    (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hr : Tendsto r F (𝓝 0)) (hq : Tendsto q F (𝓝 p))
    (hY : Tendsto Y F (𝓝 y)) (hZ : Tendsto Z F (𝓝 z))
    (hs : ∀ᶠ i in F, b.OpenPath c (r i,q i,Y i) ∧ d.OpenPath c (r i,(q i).flip,Z i) ∧
      (q i).g = 1) :
    Tendsto (fun i => (u.costValue c v (r i,(q i).flip,Z i)-w.costValue c v (r i,q i,Y i))-
      logRatio c (r i) (Y i) (Z i)) F atTop ∧
    Tendsto (fun i => (u.costSlope c v (r i,(q i).flip,Z i)-w.costSlope c v (r i,q i,Y i))-
      logRatio c (r i) (Y i) (Z i)) F atTop := by
  have ht : Tendsto (fun i => (q i).flip) F (𝓝 p.flip) :=
    ((Settings.flip_c (n := 1)).continuous.tendsto _).comp hq
  have hh := hu.critical hc hL hm (by simp [hd]) hg (by simp [hb]) hz hr ht hZ
    (hs.mono fun _ hi => hi.2)
  obtain ⟨A,hA⟩ := hw.favorable hc hK hm hd hg (by rw [hb];norm_num) hy hr hq hY
    (hs.mono fun _ hi => ⟨hi.1,hi.2.2⟩)
  refine ⟨(subtract_bounded hh.1 (hA.mono fun _ hi => hi.1)).congr' ?_,
    (subtract_bounded hh.2 (hA.mono fun _ hi => hi.2)).congr' ?_⟩
  · filter_upwards [hs] with i hi
    exact (w.subtract u c (r i) v (q i) hi.1.2.2.1 hi.2.1.2.2.1).1.symm
  · filter_upwards [hs] with i hi
    exact (w.subtract u c (r i) v (q i) hi.1.2.2.1 hi.2.1.2.2.1).2.symm

@[simp] lemma Settings.flip_flip (p : Settings) : p.flip.flip = p := by
  simp [Settings.flip,Settings.m,Settings.a,Settings.k,Settings.b,Settings.g,Settings.δ]

lemma Weight.Near.critical_negative (hw : w.Near c v ε p y) (hu : u.Near c v δ p.flip z)
    (hc : 0 < c) (hK : IsCompact K) (hL : IsCompact L)
    (hm : p.m = 0) (hd : p.δ = 0) (hg : p.g = 1) (hb : p.b = 2)
    (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hr : Tendsto r F (𝓝 0)) (hq : Tendsto q F (𝓝 p))
    (hY : Tendsto Y F (𝓝 y)) (hZ : Tendsto Z F (𝓝 z))
    (hs : ∀ᶠ i in F, b.OpenPath c (r i,q i,Y i) ∧ d.OpenPath c (r i,(q i).flip,Z i) ∧
      (q i).g = 1) :
    Tendsto (fun i => (u.costValue c v (r i,(q i).flip,Z i)-w.costValue c v (r i,q i,Y i))-
      logRatio c (r i) (Y i) (Z i)) F atBot ∧
    Tendsto (fun i => (u.costSlope c v (r i,(q i).flip,Z i)-w.costSlope c v (r i,q i,Y i))-
      logRatio c (r i) (Y i) (Z i)) F atBot := by
  have ht : Tendsto (fun i => (q i).flip) F (𝓝 p.flip) :=
    ((Settings.flip_c (n := 1)).continuous.tendsto _).comp hq
  have hh : w.Near c v ε p.flip.flip y := by simpa using hw
  have hs' : ∀ᶠ i in F, d.OpenPath c (r i,(q i).flip,Z i) ∧
      b.OpenPath c (r i,(q i).flip.flip,Y i) ∧ (q i).flip.g = 1 := by
    filter_upwards [hs] with i hi
    rw [Settings.flip_flip]
    exact ⟨hi.2.1,hi.1,hi.2.2⟩
  have hx := hu.critical_pair hh hc hL hK hm (by simp [hd]) hg (by simp [hb]) hz hy hr ht hZ hY hs'
  simp only [Settings.flip_flip] at hx
  refine ⟨tendsto_neg_atTop_iff.mp (hx.1.congr' ?_),
    tendsto_neg_atTop_iff.mp (hx.2.congr' ?_)⟩ <;>
    filter_upwards [hs] with i hi <;>
    simp only [logRatio,Real.log_div hi.1.2.2.1.ne' hi.2.1.2.2.1.ne',
      Real.log_div hi.2.1.2.2.1.ne' hi.1.2.2.1.ne'] <;> ring

theorem stop_pair (hd : p.δ = 0) (n N : ℕ) :
    ∃ M : ℝ, ∃ b : Chart (outer M) (n+1), ∃ w : Weight b (N+1),
    ∃ D : ℝ, ∃ d : Chart (outer D) (n+1), ∃ u : Weight d (N+1),
      ∀ᶠ c in 𝓝[>] (0:ℝ), ∃ ε > 0, ∃ δ > 0, ∀ v ∈ Ioc (0:ℝ) (min ε δ),
        (∀ y ≥ 0, w.Near c v ε p y) ∧ (∀ z ≥ 0, u.Near c v δ p.flip z) := by
  obtain ⟨M,b,w,h⟩ := stop_near p hd n N
  obtain ⟨D,d,u,h'⟩ := stop_near p.flip (by simp [hd]) n N
  refine ⟨M,b,w,D,d,u,?_⟩
  filter_upwards [h,h'] with c hc hc'
  obtain ⟨ε,hε,hv⟩ := hc
  obtain ⟨δ,hδ,hv'⟩ := hc'
  exact ⟨ε,hε,δ,hδ,fun v hvt =>
    ⟨hv v ⟨hvt.1,hvt.2.trans (min_le_left _ _)⟩,hv' v ⟨hvt.1,hvt.2.trans (min_le_right _ _)⟩⟩⟩

end CrossZero.Horizontal
