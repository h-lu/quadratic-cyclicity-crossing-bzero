module

public import CrossZero.ProjectionStart

@[expose] public section

/-! With a positive comparison there is no reversal of the
derivative compatible with a zero and the preceding cut. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Corner
open Horizontal Fiber Saddle
variable {c s t u v a w κ y : ℝ} {p : Settings} {x : Family} {z : Zoom}
variable {K : Set BasePoint} {N : ℕ} {b : Chart K (8+1)}
  {W : Weight b (N+1)} {M : ℝ}
open Peak (atTime)

lemma Span.oriented {D q F T : ℝ → ℝ} {β ρ l r : ℝ}
    (h : Span D q β l t r)
    (hs : ∀ x ∈ Icc l r, Test D q F T ρ β x ∧ 0 < T x) :
    β*deriv D (q t) < 0 := by
  apply Peak.Prefix.directed _ h.zero
  apply Peak.Prefix.at_end h.hi h.start (fun _ hu => h.smooth _ (h.before hu))
    (fun _ hu => h.turns _ (h.before hu))
  have hc : ContinuousOn F (Icc l r) := fun x hx =>
    (hs x hx).1.rate.choose_spec.2.differentiableAt.continuousAt.continuousWithinAt
  constructor
  · intro hb ht x hx
    have hi := h.before hx
    obtain ⟨hr,hu⟩ := hs x hi
    rcases le_or_gt ρ 0 with hp|hp
    · exact (hr.unit.pos (hr.left hb hp)).le
    have hm : StrictMonoOn F (Icc l r) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hc
      intro y hy
      obtain ⟨hy',hz⟩ := hs y (interior_subset hy)
      obtain ⟨k,hk,he⟩ := hy'.rate
      exact he.deriv.trans_gt (mul_pos (mul_pos hk hp) hz)
    obtain ⟨_,hk,he,_⟩ := hr.unit
    rw [he]
    exact mul_nonneg hk.le ((le_of_not_gt fun hh =>
      ht.not_gt ((hs t h.here).1.unit.neg hh)).trans (hm.monotoneOn h.here hi hx.1))
  intro hb ht x hx
  have hi := h.before hx
  obtain ⟨hr,hu⟩ := hs x hi
  rcases le_or_gt 0 ρ with hp|hp
  · exact (hr.unit.neg (hr.right hb hp)).le
  have hm : StrictAntiOn F (Icc l r) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hc
    intro y hy
    obtain ⟨hy',hz⟩ := hs y (interior_subset hy)
    obtain ⟨k,hk,he⟩ := hy'.rate
    exact he.deriv.trans_lt (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hk hp) hz)
  obtain ⟨_,hk,he,_⟩ := hr.unit
  rw [he]
  exact mul_nonpos_of_nonneg_of_nonpos hk.le ((hm.antitoneOn h.here hi hx.1).trans
    (le_of_not_gt fun hh => ht.not_gt ((hs t h.here).1.unit.pos hh)))

open Center
namespace Pair
variable (h : Pair W c v)
variable {ι : Type*} {F : Filter ι} {P : ι → Params} {Z : ι → Zoom}
  {X : ι → ℝ} {Y : ι → Data} {G A : ℝ}

def PositiveTesting (F : Filter ι) (Z : ι → Zoom) : Prop :=
  ∃ (R : ι → ℝ) (A T : ι → ℝ → ℝ), ∀ᶠ y in Peak.Inside F, h.valid (Peak.sampled Z y) →
    Test ((UpperArc.field c (Z y.1)).D 1) (h.level (Z y.1)) (A y.1) (T y.1)
      (R y.1) (UpperArc.field c (Z y.1)).signedPhase y.2 ∧ 0 < T y.1 y.2

theorem positive_test [NeBot F] (s : Escape F P (fun i => (P i).α) X 1 0)
    (hn : ∀ᶠ i in F, (P i).n < 3)
    (hy : Controlled F c G A Y)
    (hz : Peak.Represents F P (fun i => (P i).α) c (chartZ c ∘ Y)) :
    h.PositiveTesting F (chartZ c ∘ Y) := by
  obtain ⟨M,hm,hp⟩ := h.solve hy
  let Q := fun i => (M i,Y i)
  have ht : Tendsto Q F (𝓝 (ref G A)) := hm.prodMk_nhds hy.1
  have ht' : Tendsto (fun x : ι × ℝ => (Q x.1,x.2)) (Peak.Inside F) (𝓝 (ref G A,(0:ℝ))) :=
    ((ht.comp tendsto_fst).prodMk_nhds tendsto_snd).mono_left Peak.inside_le
  have hu : Tendsto (fun x : ι × ℝ => run (Q x.1) x.2) (Peak.Inside F) (𝓝 (ref G A)) :=
    ((run_c (n := 1)).continuous.tendsto (ref G A,0)).comp ht'
  refine ⟨fun i => h.R₀ (Y i),fun i => along h.F₁ (Q i),fun i => along h.T (Q i),?_⟩
  filter_upwards [tendsto_fst.eventually hp,hu.eventually (h.compare_test G A),
    hu.eventually (h.signs G A),ht'.eventually (h.strict_T G A),Peak.inside_time,
    tendsto_fst.eventually (h.physical_start s hz hn),
    tendsto_fst.eventually (hz.laws h.scale s.pos)] with x hv ht hs hi hp' he hf hx
  have hh := hv.time x.2
  have htest := ht hh hx (hs hh hx)
  refine ⟨htest,?_⟩
  rcases le_or_gt (P x.1).signedPhase 0 with hb|hb
  · exact htest.pos (by rw [← hf.2.2.1] at hb;exact hb)
  apply lt_of_le_of_lt _ (hi hp')
  change 0 ≤ h.T (run (Q x.1) 0)
  rw [T,Z,viewZ_run]
  have hη : h.η (atTime (viewZ c (Q x.1)) 0) = 0 := he.1
  rw [hη,zero_mul,_root_.sub_zero,show h.m (zoom (atTime (viewZ c (Q x.1)) 0)) = 0
    by simp [m,End.M,zoom,atTime],zero_mul,_root_.sub_zero]
  exact he.2 hb

end Pair
end CrossZero.UpperArc.Corner
