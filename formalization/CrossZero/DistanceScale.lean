module

public import CrossZero.DistanceBand

@[expose] public section

/-! One scale for the two possible outer positions.  Its square is
max(-k,α²/4), even when k is nonnegative. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Distance

open Radius UpperArc

def scale (p : Params) := max (Real.sqrt (-p.k)) (p.α/2)

lemma scale_sq (p : Params) (ha : 0 ≤ p.α) :
    scale p ^ 2 = max (-p.k) (p.α^2/4) := by
  by_cases h : -p.k ≤ p.α^2/4
  · have hh : Real.sqrt (-p.k) ≤ p.α/2 := by
      rw [Real.sqrt_le_iff]
      constructor <;> nlinarith
    rw [scale,max_eq_right hh,max_eq_right h]
    ring
  have hp : 0 ≤ -p.k := le_trans (by positivity) (le_of_not_ge h)
  have hr := Real.sq_sqrt hp
  have hh : p.α/2 ≤ Real.sqrt (-p.k) := by nlinarith [Real.sqrt_nonneg (-p.k)]
  rw [scale,max_eq_left hh,hr,max_eq_left (le_of_not_ge h)]

lemma scale_limit : Tendsto scale (𝓝 0) (𝓝 0) := by
  have h : Continuous scale := by unfold scale Params.k Params.α; fun_prop
  simpa [scale,Params.k,Params.α] using h.tendsto 0

lemma scale_pos {p : Params} (h : Realization.Row p) : 0 < scale p :=
  (half_pos h.pos).trans_le (le_max_right _ _)

lemma lower_B : ∀ᶠ p : Params in 𝓝 0, Realization.Row p → -2*scale p^2 < p.B := by
  have ht : Tendsto (fun p : Params => p.k) (𝓝 0) (𝓝 0) := continuousAt_snd.fst.tendsto
  have hg : Tendsto Mixed.gain (𝓝 0) (𝓝 1) := by
    simpa [Mixed.gain_zero] using Mixed.gain_smooth.continuousAt.tendsto
  filter_upwards [(hg.comp ht).eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1)),
    ht.eventually (lt_mem_nhds (by norm_num : (-1:ℝ)/4 < 0))] with p hp hk hr
  change 1/2 < Mixed.gain p.k at hp
  have ht' : 0 < 1+4*p.k := by linarith
  have h := mul_lt_mul_of_pos_right hr.gap (show 0 < Mixed.gain p.k by linarith)
  rw [Mixed.star_mul ht'] at h
  have hs := scale_sq p hr.pos.le
  have hl : -p.k ≤ scale p^2 := hs.symm ▸ le_max_left _ _
  apply lt_of_mul_lt_mul_right _ (by linarith : 0 ≤ Mixed.gain p.k)
  nlinarith [mul_le_mul_of_nonneg_left hp.le (sq_nonneg (scale p))]

lemma upper_k : ∀ᶠ p : Params in 𝓝 0, Realization.Row p → p.k < scale p^2/4 := by
  filter_upwards [Realization.narrow (by norm_num : (0:ℝ)<1/16)] with p h hr
  rw [scale_sq p hr.pos.le]
  linarith [h hr,le_max_right (-p.k) (p.α^2/4)]

lemma top_cap : ∀ᶠ x in (𝓝 (0:Params)) ×ˢ (atTop : Filter ℝ),
    x.1.regular x.2 → -1 < x.1.k*x.2 := by
  have hc : Continuous (fun x : Params × ℝ => 1-x.1.α*x.1.δ-x.1.b*x.1.δ*x.2+
      x.1.B*x.1.δ^2*x.2^2) := by unfold Params.B Params.b Params.δ Params.α; fun_prop
  have ht : Tendsto (fun x : Params × ℝ => (x.1,x.2⁻¹)) ((𝓝 0) ×ˢ atTop) (𝓝 (0,0)) :=
    tendsto_fst.prodMk_nhds (tendsto_inv_atTop_zero.comp tendsto_snd)
  filter_upwards [ht.eventually ((hc.tendsto (0,0)).eventually (lt_mem_nhds (a := (0:ℝ))
    (by norm_num [Params.α,Params.δ,Params.B,Params.b])))] with x h hr
  apply lt_of_mul_lt_mul_right _ hr.1.le
  have hn := hr.2
  unfold Params.Gq G at hn
  simp only [div_eq_mul_inv,← inv_pow] at hn
  linarith

variable {ι : Type*} {F : Filter ι} {U : Ultrafilter ι} {D : ι → ℝ}
  {Y : ι → QuadField} {Γ : ι → Fin 3 → Orbit} {r : ℝ}
namespace Family
variable (s : Family F D Y Γ)
include s

lemma scaled_lower {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1) :
    ∀ᶠ i in F, 1-ε < scale (principal (Y i))^2 * largest (Y i) (Γ i) := by
  filter_upwards [s.leaves 4 he he',s.row,s.tall.eventually (eventually_gt_atTop 0),
    (principal_limit.comp s.field).eventually upper_k] with i hl hr hQ hk
  let p := principal (Y i)
  let Q := largest (Y i) (Γ i)
  change 0 < Q at hQ
  change Realization.Row p at hr
  specialize hk hr
  by_contra! hf
  change scale p ^ 2 * Q ≤ 1-ε at hf
  have h : max (-p.k) (p.α^2/4) * Q ≤ 1-ε := by rwa [← scale_sq p hr.pos.le]
  have hp := (mul_le_mul_of_nonneg_right (le_max_right (-p.k) (p.α^2/4)) hQ.le).trans h
  have hn := (mul_le_mul_of_nonneg_right (le_max_left (-p.k) (p.α^2/4)) hQ.le).trans h
  apply hl
  change Band 4 ε p Q
  have hh : 0 < p.α*Real.sqrt Q := mul_pos hr.pos (Real.sqrt_pos.mpr hQ)
  refine ⟨?_,by linarith,?_⟩
  · rw [abs_of_pos hh]
    have heq : (p.α*Real.sqrt Q)^2 = p.α^2*Q := by rw [mul_pow,Real.sq_sqrt hQ.le]
    nlinarith
  · change p.k < scale p^2 / 4 at hk
    linarith [mul_lt_mul_of_pos_right hk hQ]

end Family
end CrossZero.Distance
