module

public import CrossZero.RadiusPull

@[expose] public section

/-! Exact restriction of the analytic separator to the six even
coefficients.  This also fixes the orientation of the normal. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Radius

variable {z : Z} {β : ℝ}

lemma factor_sym (β : ℝ) (z : Z) : factor (sym β z) = (z.t+2*β)*L z := by
  simp [factor,sym,L]

lemma normal_sym : ∀ᶠ x : ℝ × Z in 𝓝 (0,z₀), normal (sym x.1 x.2) = coeff x.1 x.2 := by
  filter_upwards [preimage_limit.eventually chart_build,
    (continuous_snd.tendsto ((0:ℝ),z₀)).eventually good_near] with x hc hz
  rw [← sym_pull hz,normal,pull,hc,par_diag]

lemma crit_ratio {t : ℝ} (ht : 0 < t) (_h : 0 < t+2*β) :
    crit (-β/t) = -β*(t+β)/(t+2*β)^2 := by
  rw [crit,show 1-2*(-β/t) = (t+2*β)/t by field_simp; ring]
  field_simp [_h.ne']
  ring

lemma psi_identity (hz : Good z) (h : 0 < z.t+2*β) :
    (factor (sym β z))^2 * (crit (coeff β z).B - (coeff β z).k) = psi β z := by
  rw [factor_sym]
  change ((z.t+2*β)*L z)^2 * (crit (-β/z.t) - (-z.v*C z/(L z)^2)) = _
  rw [crit_ratio hz.1 h]
  calc
    _ = z.v*C z*(z.t+2*β)^2-β*(z.t+β)*(L z)^2 := by
      field_simp [hz.2.2.ne]
      ring
    _ = _ := by
      unfold psi C L
      field_simp [hz.1.ne']
      ring

lemma good_sym : ∀ᶠ x : ℝ × Z in 𝓝 (0,z₀), Good x.2 ∧ 0 < x.2.t+2*x.1 := by
  have ht : Continuous (fun x : ℝ × Z => x.2.t + 2*x.1) := by unfold Z.t; fun_prop
  exact ((continuous_snd.tendsto ((0:ℝ),z₀)).eventually good_near).and
    ((ht.tendsto (0,z₀)).eventually (lt_mem_nhds (by norm_num [z₀,Z.t])))

lemma sep_sym : ∀ᶠ x : ℝ × Z in 𝓝 (0,z₀), sep (sym x.1 x.2) = psi x.1 x.2 := by
  filter_upwards [good_sym,normal_sym] with x h he
  rw [sep,he,psi_identity h.1 h.2]

lemma on_boundary (hz : Good z) (hb : 0 < β) (hv : psi β z = 0) :
    (coeff β z).B < 0 ∧ (coeff β z).k = crit (coeff β z).B := by
  have h : 0 < z.t+2*β := by have := hz.1; positivity
  have hf : factor (sym β z) ≠ 0 := by rw [factor_sym]; exact mul_ne_zero h.ne' hz.2.2.ne
  have he := (psi_identity hz h).trans hv
  exact ⟨div_neg_of_neg_of_pos (neg_neg_of_pos hb) hz.1,
    (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hf))).symm⟩

end CrossZero.Radius
