module

public import CrossZero.AngleIntegral

@[expose] public section

/-! Comparison for the very same field. On the right the field
is reversed and reflected. Keep the exact logarithmic coefficient
so that no comparability of the feet is needed. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Horizontal
variable {n N : ℕ} {K L : Set BasePoint} {c y z r ε v : ℝ} {p : Settings}

def logRatio (c r y z : ℝ) := ((c*r)^2-1)*Real.log (z/y)

lemma largeLog_sub (c r m : ℝ) (hy : 0 < y) (hz : 0 < z) :
    largeLog c r m z-largeLog c r m y = logRatio c r y z := by
  rw [largeLog,largeLog,logRatio,Real.log_div hz.ne' hy.ne']
  ring

namespace Weight
variable {b : Chart K n} {d : Chart L n} (w : Weight b N) (u : Weight d N)

lemma subtract (c r v : ℝ) (p : Settings) (hy : 0 < y) (hz : 0 < z) :
    (u.costValue c v (r,p.flip,z)-w.costValue c v (r,p,y))-logRatio c r y z =
      u.adjustedValue c v (r,p.flip,z)-w.adjustedValue c v (r,p,y) ∧
    (u.costSlope c v (r,p.flip,z)-w.costSlope c v (r,p,y))-logRatio c r y z =
      u.adjustedSlope c v (r,p.flip,z)-w.adjustedSlope c v (r,p,y) := by
  rw [← largeLog_sub c r p.m hy hz]
  simp only [adjustedValue,adjustedSlope,Settings.flip_m]
  constructor <;> ring

def LargeAt (c v ε : ℝ) (p : Settings) (y : ℝ) :=
  ContDiffAt ℝ n (w.largeValue c (fixedV v)) (0,p,y) ∧
  ContDiffAt ℝ n (w.largeSlope c (fixedV v)) (0,p,y) ∧
  ∃ C > 0, ∀ᶠ x in 𝓝 ((0:ℝ),p,y), LargePositive x → w.LargePassage c v C ε x

lemma compare {α : Type*} {F : Filter α} {f : α → ℝ} {q : α → Settings}
    {Y Z : α → ℝ} {ε' : ℝ} (hd : p.δ = 0) (hm : p.m = 0) (hg : p.g = 1) (hb : |p.b| < 2)
    (hw : w.LargeAt c v ε p y) (hu : u.LargeAt c v ε' p.flip z)
    (hf : Tendsto f F (𝓝 0)) (hq : Tendsto q F (𝓝 p))
    (hy : Tendsto Y F (𝓝 y)) (hz : Tendsto Z F (𝓝 z))
    (hp : ∀ᶠ i in F, 0 < f i ∧ 0 < (q i).m ∧ (q i).g = 1 ∧ 0 < Y i ∧ 0 < Z i) :
    Tendsto (fun i => (u.costValue c v (f i,(q i).flip,Z i)-w.costValue c v (f i,q i,Y i))-
      logRatio c (f i) (Y i) (Z i)) F (𝓝 (angular (-p.b))) ∧
    Tendsto (fun i => (u.costSlope c v (f i,(q i).flip,Z i)-w.costSlope c v (f i,q i,Y i))-
      logRatio c (f i) (Y i) (Z i)) F (𝓝 (angular (-p.b))) := by
  have h₁ := hf.prodMk_nhds (hq.prodMk_nhds hy)
  have ht : Tendsto (fun i => (q i).flip) F (𝓝 p.flip) :=
    ((Settings.flip_c (n := 1)).continuous.tendsto _).comp hq
  have h₂ := hf.prodMk_nhds (ht.prodMk_nhds hz)
  obtain ⟨hv,hs,C,_,he⟩ := hw
  obtain ⟨hv',hs',C',_,he'⟩ := hu
  have hl := large_limits (C := C) (ε := ε) hd hm h₁ hv hs (by
    filter_upwards [h₁.eventually he,hp] with i hi h
    exact hi ⟨h.1,h.2.1,h.2.2.2.1,h.2.2.1⟩)
  have hr := large_limits (C := C') (ε := ε') (by simp [hd] : p.flip.δ = 0) hm h₂ hv' hs' (by
    filter_upwards [h₂.eventually he',hp] with i hi h
    exact hi ⟨h.1,h.2.1,h.2.2.2.2,h.2.2.1⟩)
  have ha : angle p.flip-angle p = angular (-p.b) :=
    angle_sub (p := p.flip) hg (by simpa using hb) hg (by simp)
  rw [← ha]
  refine ⟨(hr.1.sub hl.1).congr' ?_,(hr.2.sub hl.2).congr' ?_⟩
  · filter_upwards [hp] with i hi
    exact (w.subtract u c (f i) v (q i) hi.2.2.2.1 hi.2.2.2.2).1.symm
  · filter_upwards [hp] with i hi
    exact (w.subtract u c (f i) v (q i) hi.2.2.2.1 hi.2.2.2.2).2.symm

end Weight

theorem large_pair (hm : p.m = 0) (hd : p.δ = 0) (hg : p.g = 1)
    (hb : |p.b| < 2) (hy : 0 ≤ y) (hz : 0 ≤ z) (n N : ℕ) :
    ∃ M : ℝ, ∃ b : Chart (outer M) (n+1), ∃ w : Weight b (N+1),
    ∃ D : ℝ, ∃ d : Chart (outer D) (n+1), ∃ u : Weight d (N+1),
      ∀ᶠ c in 𝓝[>] (0:ℝ), ∃ ε > 0, ∃ ε' > 0,
        ∀ v ∈ Ioc (0:ℝ) (min ε ε'), w.LargeAt c v ε p y ∧ u.LargeAt c v ε' p.flip z := by
  obtain ⟨M,b,w,h⟩ := large_passage hm hd hg hb hy n N
  obtain ⟨D,d,u,h'⟩ := large_passage (p := p.flip) hm (by simp [hd]) hg (by simpa using hb) hz n N
  refine ⟨M,b,w,D,d,u,?_⟩
  filter_upwards [h,h'] with c hc hc'
  obtain ⟨ε,hε,hv⟩ := hc
  obtain ⟨ε',hε',hv'⟩ := hc'
  exact ⟨ε,hε,ε',hε',fun v hvt =>
    ⟨hv v ⟨hvt.1,hvt.2.trans (min_le_left _ _)⟩,hv' v ⟨hvt.1,hvt.2.trans (min_le_right _ _)⟩⟩⟩

end CrossZero.Horizontal
