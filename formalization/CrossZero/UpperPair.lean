module

public import CrossZero.UpperSlope

@[expose] public section

/-! Simultaneous entrance maps for the two actual shots of one field. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.UpperArc
open Horizontal Saddle
variable {n N : ℕ} {K K' : Set BasePoint} {v c a k T M : ℝ}
  {b : Chart K (n+1)} {b' : Chart K' (n+1)} {w : Weight b (N+1)} {u : Weight b' (N+1)}
  {x : Family}

def swap (x : Family) : Family := (x.1.flip,x.2)

@[fun_prop] lemma swap_c {r : ℕ∞ω} : ContDiff ℝ r swap :=
  (Settings.flip_c.comp contDiff_fst).prodMk contDiff_snd

@[simp] lemma swap_limit (a k T : ℝ) : swap (atLimit a k,T) = (atLimit (-a) k,T) := by
  simp [swap,Settings.flip,atLimit,Settings.m,Settings.a,Settings.b,Settings.k,Settings.g,Settings.δ]

lemma flip_passes (p : Params) (Q : ℝ) :
    Reaches ((-1:ℝ) • p.field) (upperTurn p.δ Q) Bottom ↔
      Reaches (rev p).field (upperTurn (rev p).δ Q) Bottom := by
  constructor
  · exact fun h => by simpa using (reflect_hit h.spec).reaches
  · intro h
    have hs : Reaches ((1:ℝ) • (rev p).field) (upperTurn (rev p).δ Q) Bottom := by simpa
    simpa using (reflect_hit hs.spec).reaches

lemma passes (c : ℝ) (x : Family) :
    (x.1.actual c).passes (Q c x) ↔ reaches c x ∧ reaches c (swap x) := by
  rw [Params.passes,flip_passes]
  have he := Settings.flip_actual x.1 c
  rw [← he]
  rfl

lemma right_eq (c : ℝ) (x : Family) : (x.1.actual c).FR = ((swap x).1.actual c).FL := by
  rw [FR_eq,← Settings.flip_actual];rfl

lemma right (c : ℝ) (x : Family) :
    (x.1.actual c).FR (Q c x) = left c (swap x) := congrFun (right_eq c x) _

def Both (f : Side w c v a k T) (g : Side u c v (-a) k T) (x : Family) :=
  f.Live x ∧ g.Live (swap x)

def Fits (M a k : ℝ) := 1 ≤ M ∧ ‖atLimit a k‖ < M ∧ ‖atLimit (-a) k‖ < M

lemma Fits.neg (h : Fits M a k) : Fits M (-a) k := ⟨h.1,h.2.2,by simpa using h.2.1⟩

theorem pair (a : ℝ) (h : Regular k T) (n N : ℕ) :
    ∃ M : ℝ, Fits M a k ∧ ∃ b : Chart (outer M) (n+1), ∃ w : Weight b (N+1),
    ∀ᶠ c in 𝓝[>] (0:ℝ), ∀ᶠ v in 𝓝[>] (0:ℝ),
      Nonempty (Side w c v a k T) ∧ Nonempty (Side w c v (-a) k T) := by
  let M := max ‖atLimit a k‖ ‖atLimit (-a) k‖ + 1
  have h₁ : ‖atLimit a k‖ < M := (le_max_left _ _).trans_lt (lt_add_one _)
  have h₂ : ‖atLimit (-a) k‖ < M := (le_max_right _ _).trans_lt (lt_add_one _)
  have hM : 1 ≤ M := by
    unfold M
    linarith [norm_nonneg (atLimit a k),le_max_left ‖atLimit a k‖ ‖atLimit (-a) k‖]
  have hk : IsCompact (outer M) := isCompact_closedBall _ _
  obtain ⟨b⟩ := chart hk (n+1)
  obtain ⟨w⟩ := Horizontal.weight b hk (N+1)
  refine ⟨M,⟨hM,h₁,h₂⟩,b,w,?_⟩
  filter_upwards [sides w hM h₁ h,sides w hM h₂ h] with c hf hg
  exact hf.and hg

theorem both_near (f : Side w c v a k T) (g : Side u c v (-a) k T) :
    ∀ᶠ x in 𝓝 (atLimit a k,T), 0 < x.1.m →
      ((x.1.actual c).passes (Q c x) ↔ Both f g x) ∧
      ((x.1.actual c).passes (Q c x) ↔ 0 < f.tail x ∧ 0 < g.tail (swap x)) := by
  have hs := (swap_c (r := 1)).continuous.tendsto (atLimit a k,T)
  rw [swap_limit] at hs
  filter_upwards [f.nearby,hs.eventually g.nearby] with x hx hy hm
  rw [passes]
  exact ⟨⟨fun h => ⟨⟨h.1,hx hm⟩,⟨h.2,hy hm⟩⟩,fun h => ⟨h.1.1,h.2.1⟩⟩,
    and_congr (hx hm).self_of_nhds.positive (hy hm).self_of_nhds.positive⟩

end CrossZero.UpperArc
