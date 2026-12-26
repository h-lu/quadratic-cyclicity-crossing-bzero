module

public import CrossZero.CuspPathTest

@[expose] public section

/-! Existence of at least one open side at regular turns, and of
the right open side if the left limiting saddle foot is stopped. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Cusp
open Horizontal UpperArc Realization
variable {K : Set BasePoint} {N n : ℕ} {b : Chart K (n+1)} {W : Weight b (N+1)}
  {p : Settings} {c a k v r θ t y l : ℝ} {z : Zoom} {x : Foot}
  {ι : Type*} {F : Filter ι} {Z : ι → Zoom} {T : ι → ℝ}
variable {U : Ultrafilter Record} {V : Record → Ultrafilter Record}
  {w : Record} {I : Filter Record} {A : Record → Zoom} {M : ℝ}

structure Gentle (b : Chart K (n+1)) (c : ℝ) (p : Settings) : Prop where
  scale : 0 < c
  mass : 0 < p.m
  left : Mild b c p
  right : Mild b c p.flip

lemma gentle_near (b : Chart K (n+1)) (hc : 0 < c) (a k : ℝ) :
    ∀ᶠ p in 𝓝 (atLimit a k), 0 < p.m → Gentle b c p := by
  have ht := (Settings.flip_c (n := 1)).continuous.tendsto (atLimit a k)
  filter_upwards [mild_near b c (p := atLimit a k) rfl,
    ht.eventually (mild_near b c (by simp [atLimit,Settings.δ,Settings.flip]))] with p hl hr hm
  exact ⟨hc,hm,hl hm,hr hm⟩

def Earlier (b : Chart K (n+1)) (c : ℝ) (p : Settings) (y : ℝ) :=
  ∃ u, 0 < u ∧ u < y ∧ 0 ≤ b.speedIn c (p,u)

lemma Gentle.one (s : Gentle b c p) (hl : 0 < l) (hr : 0 < r)
    (he : p.g < 0 → Earlier b c p l ∨ Earlier b c p.flip r) :
    ClearPath b c (p,l) ∨ ClearPath b c (p.flip,r) := by
  rcases lt_or_ge p.g 0 with hg|hg
  · rcases he hg with ⟨_,hu,h₁,hs⟩|⟨_,hu,h₁,hs⟩
    · exact Or.inl (s.left.past s.scale s.mass hg.le hu h₁ hs)
    exact Or.inr (s.right.past s.scale s.mass hg.le hu h₁ hs)
  rcases le_total p.b 0 with hb|hb
  · exact Or.inl (s.left.clear s.scale s.mass hl hg hb)
  exact Or.inr (s.right.clear s.scale s.mass hr hg (neg_nonpos.mpr hb))

lemma Gentle.second (s : Gentle b c p) (hl : 0 < l) (hr : 0 < r) (hr' : r < y)
    (hu : p.m*l ≤ 1) (hs : b.speedIn c (p,l) = 0) (ht : 0 < b.speedIn c (p.flip,r)) :
    ClearPath b c (p.flip,y) := by
  rcases le_total p.g 0 with hg|hg
  · exact s.right.past s.scale s.mass hg hr hr' ht.le
  have hb := s.left.force s.scale s.mass hg hl hu hs
  exact s.right.clear s.scale s.mass (hr.trans hr') hg (neg_nonpos.mpr hb.le)

lemma inlet_sign (h : Station W c v p.a p.k) (hd : p.δ = 0) (hy : 0 ≤ y) :
    ∀ᶠ z in 𝓝 ((0:ℝ),p,y), 0 < z.1 → 0 < z.2.1.m → 0 < z.2.2 →
      (0 < W.reduced c (fixedV v) z ↔ 0 < b.speedIn c (zoom z)) ∧
      (W.reduced c (fixedV v) z = 0 ↔ b.speedIn c (zoom z) = 0) ∧
      largeEntry z < 1 := by
  have ht : Tendsto zoom (𝓝 (0,p,y)) (𝓝 (atLimit p.a p.k,y)) := by
    rw [← zoom_zero hd]
    exact (zoom_c (s := 1)).continuous.tendsto _
  have hh := W.denominator_near (Nat.succ_pos _) h.exit h.norm hy
    (V := fixedV v) h.level contDiffAt_const
  filter_upwards [ht.eventually hh,ht.eventually (inlet_near h hy)]
    with z hz hi hr hm hu
  have hs := hz.2.1
  have hv := pow_pos (mul_pos h.exit.scale hr) 2
  refine ⟨?_,?_,by rw [largeEntry_eq];exact (hi (mul_pos hr hm) hu).range.2⟩
  · rw [W.reduced_eq _ h.exit.scale hr z.2.1 hu.le,Weight.reciprocal,
      div_pos_iff_of_pos_right hs,div_pos_iff_of_pos_right hv]
  rw [W.reduced_eq _ h.exit.scale hr z.2.1 hu.le,Weight.reciprocal,div_eq_zero_iff,
    div_eq_zero_iff,or_iff_left hs.ne',or_iff_left hv.ne']

end CrossZero.Cusp
