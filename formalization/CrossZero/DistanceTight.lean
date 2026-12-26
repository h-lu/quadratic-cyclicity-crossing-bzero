module

public import CrossZero.DistancePrincipal

@[expose] public section

/-! A coefficient ratio below one forces the negative-k regime and a
vanishing rescaled tilt. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Distance

variable {ι : Type*} {F : Filter ι} {U : Ultrafilter ι} {D : ι → ℝ}
  {Y : ι → QuadField} {Γ : ι → Fin 3 → Orbit} {r : ℝ}

variable {v : QuadField} {c : ℝ}

lemma Family.size_limit (s : Family F D Y Γ) (hp : 0 < v.p02)
    (hv : Tendsto (fun i => direction (D i) (Y i)) F (𝓝 v)) :
    Tendsto (fun i => size (Y i)/Real.sqrt (D i)) F (𝓝 (Real.sqrt v.p02)) := by
  obtain ⟨_,hk,a,ha⟩ := s.linear_coeff hv
  have hz : Tendsto (fun i => (principal (Y i)).α^2/4/D i) F (𝓝 0) := by
    have ht := (((ha.pow 2).mul s.small).div_const 4)
    rw [mul_zero,zero_div] at ht
    apply ht.congr'
    filter_upwards [s.positive] with i hi
    field_simp
  have ht := (hk.max hz).sqrt
  rw [max_eq_left hp.le] at ht
  apply ht.congr'
  filter_upwards [s.positive,s.size_pos,s.row] with i hd hh hr
  rw [max_div_div_right hd.le,← scale_sq _ hr.pos.le,Real.sqrt_div (sq_nonneg _),
    Real.sqrt_sq (scale_pos hr).le]
  rfl

lemma Family.tilt_limit (s : Family F D Y Γ) (hp : 0 < v.p02)
    (hv : Tendsto (fun i => direction (D i) (Y i)) F (𝓝 v)) :
    Tendsto (fun i => (principal (Y i)).α / size (Y i)) F (𝓝 0) := by
  obtain ⟨_,_,a,ha⟩ := s.linear_coeff hv
  have ht := (ha.mul s.small.sqrt).div (s.size_limit hp hv) (Real.sqrt_pos.mpr hp).ne'
  rw [Real.sqrt_zero,mul_zero,zero_div] at ht
  apply ht.congr'
  filter_upwards [s.positive,s.size_pos] with i hd hh
  rw [Pi.div_apply]
  field_simp
  rw [Real.sq_sqrt hd.le]

lemma Family.tight_limit (s : Family F D Y Γ) (hc : 0 < c) (hx : v.p20 < 1) (hp : 0 < v.p02)
    (hv : Tendsto (fun i => direction (D i) (Y i)) F (𝓝 v)) :
    Tendsto (fun i => abscissa c (Y i) (Γ i)) F (𝓝 1) := by
  apply s.sample_limit hc _ (s.tilt_limit hp hv)
  filter_upwards [(s.linear_coeff hv).1.eventually (gt_mem_nhds (sub_neg.mpr hx)),
    s.positive] with i hi hd
  have he := (div_lt_iff₀ hd).mp hi
  linarith

lemma Family.oblique (s : Family F D Y Γ) (hc : 0 < c) (hx : v.p20 < 1) (hp : 0 < v.p02)
    (hv : Tendsto (fun i => direction (D i) (Y i)) F (𝓝 v)) :
    Lower F (fun i => setDist (D i) (Γ i)/Real.sqrt (D i))
      ((1-Real.sqrt v.p02)/length 1 c) := by
  obtain ⟨h₁,h₂,h₃⟩ := s.side_info hc zero_le_one (s.tight_limit hc hx hp hv)
  have ht := h₂.sub (h₁.mul (s.size_limit hp hv))
  rw [show 1/length 1 c - 1/length 1 c*Real.sqrt v.p02 = (1-Real.sqrt v.p02)/length 1 c by ring] at ht
  intro a ha
  filter_upwards [ht.eventually (lt_mem_nhds ha),s.positive,s.size_pos,h₃] with i hi hd hh he
  have hh' := (coord_le_dist _ _ 2).trans he
  rw [div_mul_div_cancel₀ hh.ne',← sub_div] at hi
  exact hi.trans_le (div_le_div_of_nonneg_right (by
    unfold alt; linarith [(abs_le.mp hh').1]) (Real.sqrt_nonneg _))

end CrossZero.Distance
