module

public import CrossZero.WedgeAll

@[expose] public section

/-! Exhaustion of high turns with nonnegative tilt. The third
alternative uses the tilt itself as the physical scale. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc
open Horizontal
variable {ι : Type*} {F : Filter ι} {P : ι → Params} {h u L : ι → ℝ}
    {a k T c v M m β γ : ℝ} {Z : ι → Zoom}
open Saddle
variable {A Q : ℝ} {p : Params} {U : Ultrafilter ι}

namespace Corner

lemma sector {ε : ℝ} (he : 0 < ε) (hh : ε*p.α^2 ≤ p.k) :
    Wedge (1/Real.sqrt ε) p := by
  refine ⟨le_trans (by positivity) hh,?_⟩
  rw [one_div,inv_mul_eq_div,le_div_iff₀ (Real.sqrt_pos_of_pos he)]
  have hs := Real.sqrt_le_sqrt hh
  rwa [Real.sqrt_mul he.le,Real.sqrt_sq_eq_abs,mul_comm] at hs

lemma cap (ha : p.α^2*Q ≤ T) (hk : p.k < p.α^2) (hQ : 0 < Q) :
    Window (max T (Real.sqrt T)) p Q := by
  have hs := Real.sqrt_le_sqrt ha
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs] at hs
  rw [Window,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact ⟨hs.trans (le_max_right ..),((mul_le_mul_of_nonneg_right hk.le hQ.le).trans ha).trans
    (le_max_left ..)⟩

theorem select (hp : Tendsto P (U : Filter ι) (𝓝 0))
    (hu : Tendsto u (U : Filter ι) atTop)
    (ha : ∀ᶠ i in (U : Filter ι), 0 ≤ (P i).α)
    (hr : ∀ᶠ i in (U : Filter ι), (P i).regular (u i)) :
    (∀ᶠ i in (U : Filter ι), TurnRule (P i) (u i)) ∨
    (∃ C, ∀ᶠ i in (U : Filter ι), Window C (P i) (u i)) ∨
    Escape (U : Filter ι) P (fun i => (P i).α) u 1 0 := by
  by_cases hs : ∃ ε > (0:ℝ), ∀ᶠ i in (U : Filter ι), ε*(P i).α^2 ≤ (P i).k
  · obtain ⟨ε,he,hs⟩ := hs
    refine Or.inl ?_
    filter_upwards [hs,(hp.prodMk hu).eventually (Wedge.rule_any
      (show 0 ≤ 1/Real.sqrt ε by positivity))] with i hi hh
    exact hh (sector he hi)
  have hk (ε : ℝ) (he : 0 < ε) : ∀ᶠ i in (U : Filter ι), (P i).k < ε*(P i).α^2 :=
    (Ultrafilter.eventually_not.mpr (fun h => hs ⟨ε,he,h⟩)).mono fun _ hi => lt_of_not_ge hi
  have hq := hu.eventually (eventually_gt_atTop 0)
  rcases unbounded_or_cap (fun i => (P i).α^2*u i) U with h|⟨T,h⟩
  · have h₁ : ∀ᶠ i in (U : Filter ι), 0 < (P i).α := by
      filter_upwards [ha,h.eventually (eventually_gt_atTop 0)] with i hi ht
      exact hi.lt_of_ne fun he => by simp [← he] at ht
    refine Or.inr (Or.inr ⟨hp,hp.snd_nhds.snd_nhds.fst_nhds,h₁,
      tendsto_const_nhds.congr' (h₁.mono fun _ hi => (div_self hi.ne').symm),?_,h⟩)
    refine tendsto_order.mpr ⟨fun t ht => ?_,fun t ht => ?_⟩
    · filter_upwards [h₁,hq,high_force hp hu,hr,h.eventually (eventually_gt_atTop (-1/t))]
        with i hi hiq hf hr' hl
      apply (lt_div_iff₀ (pow_pos hi 2)).mpr
      apply lt_of_mul_lt_mul_right _ hiq.le
      rw [mul_assoc,mul_comm t]
      exact ((div_lt_iff_of_neg ht).mp hl).trans (hf hr')
    filter_upwards [h₁,hk t ht] with i hi hi'
    exact (div_lt_iff₀ (pow_pos hi 2)).mpr hi'
  refine Or.inr (Or.inl ⟨max T (Real.sqrt T),?_⟩)
  filter_upwards [h,hk 1 one_pos,hq] with i hi hi' hh
  exact cap hi (by simpa only [one_mul] using hi') hh

end Corner
end CrossZero.UpperArc
