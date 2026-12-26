module

public import CrossZero.EquatorOpen

@[expose] public section

/-! A common physical parameter, chart, level and weight for the
two nonsingular angular flights. -/
noncomputable section
open Set Filter Topology Real
open scoped ContDiff
namespace CrossZero.UpperArc.Equator
open Horizontal Saddle
variable {a c v M s : ℝ} {K : Set BasePoint} {N : ℕ}
    {b : Chart K (8+1)} {w : Weight b (N+1)} {p : Settings} {x : Family}

variable (f : Leg w c v a) (g : Leg w c v (-a))

lemma pair_near : ∀ᶠ x in 𝓝 (tip a), 0 < x.1.m → 0 < x.2 →
    ∀ᶠ y in 𝓝 x, PairAt w c v f g y := by
  filter_upwards [eventually_eventually_nhds.mpr (near f g)] with x hx hm hs
  filter_upwards [hx,continuousAt_fst.fst.fst.eventually (lt_mem_nhds hm),
    continuousAt_snd.eventually (lt_mem_nhds hs)] with y hy hm' hs'
  exact hy hm' hs'

def compare (d : ℝ) (x : Family) :=
  cost w c v d x.1.flip (g.L (swap x))-cost w c v d x.1 (f.L x)
    +d*(f.logRate x-g.logRate (swap x))

lemma test (h : ∀ᶠ y in 𝓝 x, PairAt w c v f g y) (ho : (x.1.actual c).openTurn (top c x))
    (d : ℝ) : (x.1.actual c).D d (top c x) = compare f g d x := by
  have hi := (show ContinuousAt (fun t => (x.1,t)) x.2 by fun_prop).eventually h
  exact Moving.test (q := fun t => top c (x.1,t)) (m := id) (p := x.1)
    (y := fun t => f.L (x.1,t)) (z := fun t => g.L (x.1.flip,t))
    (u := fun t => f.rate (x.1,t)) (j := fun t => g.rate (x.1.flip,t)) hi ho d

def physicalN (d : ℝ) (x : Family) :=
  sectionN d (cap w c v d x.1 (f.L x)) (cap w c v d x.1.flip (g.L (swap x)))
    (f.rate x) (g.rate (swap x)) (f.change x) (g.change (swap x))

lemma gradient :
    ∀ᶠ x in 𝓝 (tip a), 0 < x.1.m → 0 < x.2 → (x.1.actual c).openTurn (top c x) →
      ∀ d > 0, ∃ e > 0, deriv ((x.1.actual c).D d) (top c x) = e * physicalN f g d x := by
  filter_upwards [pair_near f g,f.motion,(swap_t a).eventually g.motion]
    with x hx h₁ h₂ hm hs ho d hd
  have hi := (show ContinuousAt (fun t => (x.1,t)) x.2 by fun_prop).eventually (hx hm hs)
  exact Moving.gradient (q := fun t => top c (x.1,t)) (m := id) (p := x.1)
    (y := fun t => f.L (x.1,t)) (z := fun t => g.L (x.1.flip,t))
    (u := fun t => f.rate (x.1,t)) (j := fun t => g.rate (x.1.flip,t))
    (α := f.change x) (β := g.change (swap x)) hi ho hd (h₁ hs).2 (h₂ hs).2

theorem pair (ha : |a| < 2) (N : ℕ) :
    ∃ M : ℝ, Fits M a 1 ∧ ∃ b : Chart (outer M) (8+1), ∃ w : Weight b (N+1),
    ∀ᶠ c in 𝓝[>] (0:ℝ), b.Slow c ∧ ∀ᶠ v in 𝓝[>] (0:ℝ),
      ∃ f : Leg w c v a, ∃ g : Leg w c v (-a), a = 0 → f.U = g.U := by
  let M := max ‖ref a‖ ‖ref (-a)‖ + 1
  have h₁ : ‖ref a‖ < M := (le_max_left _ _).trans_lt (lt_add_one _)
  have h₂ : ‖ref (-a)‖ < M := (le_max_right _ _).trans_lt (lt_add_one _)
  have hM : 1 ≤ M := by
    unfold M
    linarith [norm_nonneg (ref a),le_max_left ‖ref a‖ ‖ref (-a)‖]
  have hk : IsCompact (outer M) := isCompact_closedBall _ _
  obtain ⟨b⟩ := chart hk (8+1)
  obtain ⟨w⟩ := Horizontal.weight b hk (N+1)
  refine ⟨M,⟨hM,h₁,h₂⟩,b,w,?_⟩
  have hh := abs_lt.mp ha
  filter_upwards [legs w hM h₁ hh.1,legs w hM h₂ (by linarith [hh.2]),
    (b.slow hk).filter_mono nhdsWithin_le_nhds] with c hf hg hb
  refine ⟨hb,?_⟩
  filter_upwards [hf,hg] with v h₁ h₂
  obtain ⟨f⟩ := h₁
  by_cases h : a = 0
  · subst a
    have h' : ∀ a' : ℝ, a' = 0 → ∃ g : Leg w c v a', f.U = g.U := by
      rintro _ rfl
      exact ⟨f,rfl⟩
    obtain ⟨g,hg'⟩ := h' _ neg_zero
    exact ⟨f,g,fun _ => hg'⟩
  exact ⟨f,h₂.some,fun h' => (h h').elim⟩

end CrossZero.UpperArc.Equator
