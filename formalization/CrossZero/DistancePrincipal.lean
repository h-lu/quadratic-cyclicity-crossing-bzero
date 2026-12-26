module

public import CrossZero.DistanceLinear

@[expose] public section

/-! The infinitesimal affine and time action does not change p20 or
p02.  The two corresponding directions constrain the limiting scale. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Distance

open Radius
variable {ι : Type*} {F : Filter ι} {U : Ultrafilter ι} {D : ι → ℝ}
  {Y : ι → QuadField} {Γ : ι → Fin 3 → Orbit} {r : ℝ}

variable {v : QuadField}

lemma Family.linear_coeff (s : Family F D Y Γ)
    (hv : Tendsto (fun i => direction (D i) (Y i)) F (𝓝 v)) :
    Tendsto (fun i => (principal (Y i)).B/D i) F (𝓝 (v.p20-1)) ∧
    Tendsto (fun i => -(principal (Y i)).k/D i) F (𝓝 v.p02) ∧
    ∃ a : ℝ, Tendsto (fun i => (principal (Y i)).α/D i) F (𝓝 a) := by
  have h := s.chart_limit hv
  have hb := (QuadField.continuous_p20.tendsto _).comp h
  have hk := (QuadField.continuous_p02.tendsto _).comp h
  have ha := ((QuadField.continuous_p11.tendsto _).comp h).abs
  rw [(chart_principal _).1] at hb
  rw [(chart_principal _).2] at hk
  refine ⟨?_,?_,|(fderiv ℝ Radius.chart (X_B 0) (v-firstQuad)).p11|,?_⟩
  · simpa [Function.comp_def,firstQuad,principal,orient_B,normal,par,Params.B,
      inv_mul_eq_div] using hb
  · simpa [Function.comp_def,firstQuad,principal,orient_k,normal,par,Params.k,
      inv_mul_eq_div] using hk
  · apply ha.congr'
    filter_upwards [s.positive] with i hi
    simp [principal,orient_alpha,normal,par,Params.α,inv_mul_eq_div,abs_div,abs_of_pos hi]

lemma p20_p02 (v : QuadField) : v.p20^2+v.p02^2 ≤ ‖v‖^2 := by
  rw [QuadField.norm_sq_eq]
  linarith [sq_nonneg v.p00,sq_nonneg v.p10,sq_nonneg v.p01,sq_nonneg v.p11,
    sq_nonneg v.q00,sq_nonneg v.q10,sq_nonneg v.q01,sq_nonneg v.q20,sq_nonneg v.q11,
    sq_nonneg v.q02]

def budget (r : ℝ) := (1+Real.sqrt (2*r^2-1))/2

lemma budget_bound {x y : ℝ} (h : x^2+y^2 ≤ r^2) (he : 1 ≤ x+y) (hx : 0 ≤ x)
    (hy : y ≤ 1) : y ≤ budget r := by
  have hsq : (2*y-1)^2 ≤ 2*r^2-1 := by
    nlinarith [sq_le_sq₀ (by linarith : 0 ≤ 1-y) hx |>.mpr (by linarith)]
  have h' := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq_eq_abs] at h'
  unfold budget
  linarith [le_abs_self (2*y-1)]

lemma Family.cone [F.NeBot] (s : Family F D Y Γ)
    (hv : Tendsto (fun i => direction (D i) (Y i)) F (𝓝 v)) :
    1 ≤ v.p20+v.p02 := by
  obtain ⟨hb,hk,_⟩ := s.linear_coeff hv
  have ht : Tendsto (fun i => (principal (Y i)).k) F (𝓝 0) :=
    (principal_limit.comp s.field).snd_nhds.fst_nhds
  have hg : Tendsto (fun i => Mixed.gain (principal (Y i)).k) F (𝓝 1) := by
    simpa [Mixed.gain_zero,Function.comp_def] using Mixed.gain_smooth.continuousAt.tendsto.comp ht
  have hh := le_of_tendsto_of_tendsto hk.neg (hb.mul hg) (by
    filter_upwards [s.row,s.positive,hg.eventually (lt_mem_nhds zero_lt_one),
      ht.eventually (lt_mem_nhds (by norm_num : (-1:ℝ)/4 < 0))] with i hr hd hg' hk'
    have he := mul_lt_mul_of_pos_right hr.gap hg'
    rw [Mixed.star_mul (by linarith)] at he
    rw [← neg_div,neg_neg,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right he.le hd.le)
  linarith

lemma constraints [F.NeBot] (s : Family F D Y Γ) (hr : r < 1) (hn : ‖v‖ = r)
    (hv : Tendsto (fun i => direction (D i) (Y i)) F (𝓝 v)) :
    v.p20 < 1 ∧ 0 < v.p02 ∧ v.p02 ≤ budget r := by
  have h := p20_p02 v
  rw [hn] at h
  have hr' : r^2 < 1 := by nlinarith [hn ▸ norm_nonneg v]
  have he := s.cone hv
  have hx : v.p20 < 1 := by nlinarith [sq_nonneg v.p02]
  have hy : v.p02 < 1 := by nlinarith [sq_nonneg v.p20]
  exact ⟨hx,by linarith,budget_bound h he (by linarith) hy.le⟩

end CrossZero.Distance
