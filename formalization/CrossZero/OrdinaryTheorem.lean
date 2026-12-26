module

public import CrossZero.FinitePassage

@[expose] public section

/-! Existence and limits for both ordinary actions for the true
quadratic field. No passage, correction or differentiability
hypothesis is imposed on that field. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Horizontal
variable {n N : ℕ} {K : Set BasePoint} {c y r ε v M C : ℝ} {p : Settings}

lemma tendsto_error {α : Type*} {F : Filter α} {f g h : α → ℝ} {u : ℝ}
    (hg : Tendsto g F (𝓝 u)) (hh : Tendsto h F (𝓝 0))
    (he : ∀ᶠ x in F, |f x-g x| ≤ h x) : Tendsto f F (𝓝 u) := by
  have h₁ : Tendsto (fun x => f x-g x) F (𝓝 0) := by
    have hl : Tendsto (fun x => -h x) F (𝓝 0) := by simpa using hh.neg
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hh
    · exact he.mono fun _ hx => (abs_le.mp hx).1
    · exact he.mono fun _ hx => (abs_le.mp hx).2
  simpa using h₁.add hg

namespace Weight
variable {b : Chart K n} {w : Weight b N}

theorem ordinary_limits {α : Type*} {F : Filter α} {z : α → Zoom}
    (hd : p.δ = 0) (ht : Tendsto z F (𝓝 (0,p,y)))
    (hv : ContDiffAt ℝ n (w.finiteValue c (fixedV v)) (0,p,y))
    (hs : ContDiffAt ℝ n (w.finiteSlope c (fixedV v)) (0,p,y))
    (he : ∀ᶠ i in F, w.OrdinaryPassage c v C ε (z i)) :
    Tendsto (w.costValue c v ∘ z) F (𝓝 (ordinaryValue (p,y))) ∧
    Tendsto (w.costSlope c v ∘ z) F (𝓝 (ordinaryValue (p,y))) := by
  have hc : ContinuousAt (fun x : Zoom => C * |x.2.1.δ|) (0,p,y) := by unfold Settings.δ;fun_prop
  have hh : Tendsto (fun i => C * |(z i).2.1.δ|) F (𝓝 0) := by
    simpa only [Function.comp_def,hd,abs_zero,mul_zero] using hc.tendsto.comp ht
  have h0 := (show ContinuousAt (fun x : Zoom => commonLog c x.1) (0,p,y) from
    ((commonLog_c c).comp continuous_fst).continuousAt).tendsto.comp ht
  have h1 := (show ContinuousAt (fun x : Zoom => commonSlope c x.1) (0,p,y) from
    ((commonSlope_c c).comp continuous_fst).continuousAt).tendsto.comp ht
  have h₂ := (hv.continuousAt.tendsto.comp ht).add h0
  have h₃ := (hs.continuousAt.tendsto.comp ht).add h1
  simp only [finiteValue_zero,commonLog_zero,add_zero] at h₂
  simp only [finiteSlope_zero,commonSlope_zero,add_zero] at h₃
  exact ⟨tendsto_error h₂ hh (he.mono fun _ h => h.value),
    tendsto_error h₃ hh (he.mono fun _ h => h.slope)⟩

end Weight

theorem ordinary_passage (hm : p.m = 1) (hd : p.δ = 0) (ho : Ordinary p y) (n N : ℕ) :
    ∃ M : ℝ, ∃ b : Chart (outer M) (n+1), ∃ w : Weight b (N+1),
      ∀ᶠ c in 𝓝[>] (0:ℝ), ∃ ε > 0, ∀ v ∈ Ioc (0:ℝ) ε,
        ContDiffAt ℝ (n+1:ℕ) (w.finiteValue c (fixedV v)) (0,p,y) ∧
        ContDiffAt ℝ (n+1:ℕ) (w.finiteSlope c (fixedV v)) (0,p,y) ∧
        ∃ C > 0, ∀ᶠ x in 𝓝 ((0:ℝ),p,y), 0 < x.1 → x.2.1.m = 1 →
          w.OrdinaryPassage c v C ε x := by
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
  have hs := w.finite_smooth (Nat.succ_pos _) (Nat.succ_pos _) hm hd ho e h
    (V := fixedV v) hv.1 contDiffAt_const
  exact ⟨hs.1,hs.2,w.ordinary_near (Nat.succ_pos _) (Nat.succ_pos _) hM h0 hd ho e h hw hv⟩

end CrossZero.Horizontal
