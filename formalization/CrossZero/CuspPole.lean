module

public import CrossZero.CuspRateJet

@[expose] public section

/-! Integrate an inverse-square bound by comparison with an explicit
primitive, keeping the estimate uniform in the position of the endpoint. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Cusp
open Horizontal UpperArc UpperArc.Corner
variable {K : Set BasePoint} {N : ℕ} {b : Chart K (8+1)} {W : Weight b (N+1)}
  {p : Settings} {c a k v r θ t y l : ℝ} {z : Zoom} {x : Foot}
  {ι : Type*} {F : Filter ι} {Z : ι → Zoom} {T : ι → ℝ}
  {h : Pair W c v}

lemma compare_inverse {f : ℝ → ℝ} {τ D : ℝ} (hd : 0 ≤ D) (hτ : τ < l) (hy : l ≤ y)
    (hf : ∀ t ∈ Icc l y, ∃ d, -D ≤ d ∧ HasDerivAt f (d/(t-τ)^2) t) :
    f l ≤ f y+D/(l-τ) := by
  let g (t : ℝ) := f t-D/(t-τ)
  have hh (t : ℝ) (ht : t ∈ Icc l y) : ∃ a, 0 ≤ a ∧ HasDerivAt g a t := by
    obtain ⟨d,hD,he⟩ := hf t ht
    have hn := (sub_pos.mpr (hτ.trans_le ht.1)).ne'
    have hu := (hasDerivAt_const t D).div ((hasDerivAt_id' t).sub_const τ) hn
    refine ⟨(d+D)/(t-τ)^2,div_nonneg (neg_le_iff_add_nonneg.mp hD) (sq_nonneg _),?_⟩
    exact (he.sub hu).congr_deriv (by simp [add_div,neg_div])
  have hm : MonotoneOn g (Icc l y) := monotoneOn_of_deriv_nonneg (convex_Icc ..)
    (fun t ht => (hh t ht).choose_spec.2.continuousAt.continuousWithinAt)
    (fun t ht => (hh t (interior_subset ht)).choose_spec.2.differentiableAt.differentiableWithinAt)
    (fun t ht => (hh t (interior_subset ht)).choose_spec.2.deriv.symm ▸
      (hh t (interior_subset ht)).choose_spec.1)
  have he := hm (left_mem_Icc.mpr hy) (right_mem_Icc.mpr hy) hy
  unfold g at he
  linarith only [he,div_nonneg hd (sub_nonneg.mpr (hτ.le.trans hy))]

lemma pole_bound {f : ℝ → ℝ} {τ D : ℝ} (hd : 0 ≤ D) (hτ : τ < l) (hy : l ≤ y)
    (hf : ∀ t ∈ Icc l y, ∃ d, |d| ≤ D ∧ HasDerivAt f (d/(t-τ)^2) t) :
    |f l| ≤ |f y|+D/(l-τ) := by
  apply abs_le.mpr
  constructor
  · have hs : -f l ≤ -f y+D/(l-τ) := by
      apply compare_inverse (f := fun t => -f t) hd hτ hy
      intro t ht
      obtain ⟨d,hD,he⟩ := hf t ht
      exact ⟨-d,neg_le_neg (abs_le.mp hD).2,he.neg.congr_deriv (neg_div _ _).symm⟩
    linarith only [hs,neg_le_abs (f y)]
  exact (compare_inverse hd hτ hy (fun t ht => by
    obtain ⟨d,hD,he⟩ := hf t ht
    exact ⟨d,(abs_le.mp hD).1,he⟩)).trans (add_le_add_left (le_abs_self _) _)

lemma bounded_near {α : Type*} [TopologicalSpace α] {x : α} {G : α → ℝ}
    (h : ContinuousAt G x) : ∃ C > (0:ℝ), ∀ᶠ y in 𝓝 x, |G y| ≤ C :=
  ⟨|G x|+1,by positivity,(h.abs.eventually (gt_mem_nhds (lt_add_one _))).mono
    fun _ hi => hi.le⟩

end CrossZero.Cusp
