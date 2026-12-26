module

public import CrossZero.LargePassage

@[expose] public section

/-! The regularized large-scale limit including vanishing feet. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Horizontal
variable {n N : ℕ} {K : Set BasePoint} {c y r ε v M C : ℝ} {p : Settings}

namespace Weight
variable {b : Chart K n} {w : Weight b N}

theorem large_limits {α : Type*} {F : Filter α} {z : α → Zoom}
    (hd : p.δ = 0) (hm : p.m = 0) (ht : Tendsto z F (𝓝 (0,p,y)))
    (hv : ContDiffAt ℝ n (w.largeValue c (fixedV v)) (0,p,y))
    (hs : ContDiffAt ℝ n (w.largeSlope c (fixedV v)) (0,p,y))
    (he : ∀ᶠ i in F, w.LargePassage c v C ε (z i)) :
    Tendsto (w.adjustedValue c v ∘ z) F (𝓝 (angle p)) ∧
    Tendsto (w.adjustedSlope c v ∘ z) F (𝓝 (angle p)) := by
  have hc : ContinuousAt (fun x : Zoom => C * |x.2.1.δ|) (0,p,y) := by unfold Settings.δ;fun_prop
  have hh : Tendsto (fun i => C * |(z i).2.1.δ|) F (𝓝 0) := by
    simpa only [Function.comp_def,hd,abs_zero,mul_zero] using hc.tendsto.comp ht
  have h₂ := hv.continuousAt.tendsto.comp ht
  have h₃ := hs.continuousAt.tendsto.comp ht
  rw [w.largeValue_zero c _ hm] at h₂
  rw [w.largeSlope_zero c _ hm] at h₃
  exact ⟨tendsto_error h₂ hh (he.mono fun _ h => h.value),
    tendsto_error h₃ hh (he.mono fun _ h => h.slope)⟩

end Weight

theorem large_passage (hm : p.m = 0) (hd : p.δ = 0) (hg : p.g = 1)
    (hb : |p.b| < 2) (hy : 0 ≤ y) (n N : ℕ) :
    ∃ M : ℝ, ∃ b : Chart (outer M) (n+1), ∃ w : Weight b (N+1),
      ∀ᶠ c in 𝓝[>] (0:ℝ), ∃ ε > 0, ∀ v ∈ Ioc (0:ℝ) ε,
        ContDiffAt ℝ (n+1:ℕ) (w.largeValue c (fixedV v)) (0,p,y) ∧
        ContDiffAt ℝ (n+1:ℕ) (w.largeSlope c (fixedV v)) (0,p,y) ∧
        ∃ C > 0, ∀ᶠ x in 𝓝 ((0:ℝ),p,y), LargePositive x →
          w.LargePassage c v C ε x := by
  let M := ‖atLimit p.a p.k‖+1
  have h0 : ‖atLimit p.a p.k‖ < M := lt_add_one _
  have hM : 1 ≤ M := by unfold M;linarith [norm_nonneg (atLimit p.a p.k)]
  have hk : IsCompact (outer M) := isCompact_closedBall _ _
  obtain ⟨b⟩ := chart hk (n+1)
  obtain ⟨w⟩ := weight b hk (N+1)
  refine ⟨M,b,w,?_⟩
  filter_upwards [w.valid (Nat.succ_pos _) hM h0] with c hc
  obtain ⟨e,h,ε,hε,hw⟩ := hc
  refine ⟨ε,hε,fun v hv => ?_⟩
  have hs := w.large_smooth (Nat.succ_pos _) (Nat.succ_pos _) hm hd hg hb hy e h
    (V := fixedV v) hv.1 contDiffAt_const
  exact ⟨hs.1,hs.2,w.large_near (Nat.succ_pos _) (Nat.succ_pos _) hM h0 hd hm hb hy e h hw hv⟩

end CrossZero.Horizontal
