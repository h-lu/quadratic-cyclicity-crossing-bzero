module

public import CrossZero.CuspPassLimit

@[expose] public section

/-! On an inward interval a logarithmic rate of increase cannot
coexist with a nonnegative function all the way down to the endpoint. -/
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

lemma log_wall {f : ℝ → ℝ} (hc : 0 < c)
    (h : ∀ᶠ t in 𝓝[>] a, 0 ≤ f t ∧ ∃ d, HasDerivAt f d t ∧ c ≤ (t-a)*d) : False := by
  obtain ⟨y,hy,h₁⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  let g := fun t => f t-c*Real.log (t-a)
  have hs (t : ℝ) (ht : t ∈ Ioo a y) : ∃ q, 0 ≤ q ∧ HasDerivAt g q t := by
    obtain ⟨_,d,hd,hl⟩ := h₁ ht
    have hp := sub_pos.mpr ht.1
    have he := hd.sub ((((hasDerivAt_id' t).sub_const a).log hp.ne').const_mul c)
    refine ⟨_,?_,he⟩
    rw [← mul_div_assoc,mul_one,sub_nonneg,div_le_iff₀ hp,mul_comm]
    exact hl
  have hm : MonotoneOn g (Ioo a y) :=
    monotoneOn_of_deriv_nonneg (convex_Ioo ..)
      (fun t ht => (hs t ht).choose_spec.2.continuousAt.continuousWithinAt)
      (fun t ht => (hs t (interior_subset ht)).choose_spec.2.differentiableAt.differentiableWithinAt)
      (fun t ht => (hs t (interior_subset ht)).choose_spec.2.deriv.symm ▸
        (hs t (interior_subset ht)).choose_spec.1)
  change a < y at hy
  obtain ⟨v,hv,hv'⟩ := exists_between hy
  have ht : Tendsto (fun t => t-a) (𝓝[>] a) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hh := (show Tendsto id (𝓝 a) (𝓝 a) from tendsto_id).sub_const a
      rw [sub_self] at hh
      exact hh.mono_left nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact sub_pos.mpr (show a < t from ht)
  obtain ⟨u,hu,hv''⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hv)).and
    ((Real.tendsto_log_nhdsGT_zero.comp ht).eventually (eventually_lt_atBot (-g v/c)))).exists
  have hu' : u ∈ Ioo a y := ⟨hu.1,hu.2.trans hv'⟩
  have hb := (lt_div_iff₀ hc).mp hv''
  have he := hm hu' ⟨hv,hv'⟩ hu.2.le
  change Real.log (u-a)*c < -g v at hb
  change f u - c*Real.log (u-a) ≤ g v at he
  linarith only [he,hb,(h₁ hu').1]

end CrossZero.Cusp
