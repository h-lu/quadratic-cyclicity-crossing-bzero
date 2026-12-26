module

public import CrossZero.DistanceLower

@[expose] public section

/-! First-order normalization with a varying direction in coefficient
space.  The ambient norm is the original Euclidean coefficient norm. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Distance

open Radius

lemma linear_limit {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E → G} {x v : E}
    {ι : Type*} {F : Filter ι} {Y : ι → E} {t : ι → ℝ}
    (hf : ContDiffAt ℝ ω f x) (hY : Tendsto Y F (𝓝 x))
    (hv : Tendsto (fun i => t i • (Y i-x)) F (𝓝 v)) :
    Tendsto (fun i => t i • (f (Y i)-f x)) F (𝓝 (fderiv ℝ f x v)) := by
  obtain ⟨K,_,a,ha,hh⟩ := taylor hf
  let L := fderiv ℝ f x
  have hg := ((hY.sub_const x).norm.const_mul K).mul hv.norm
  rw [sub_self,norm_zero,mul_zero,zero_mul] at hg
  have he : Tendsto (fun i => t i • (f (Y i)-f x) - L (t i • (Y i-x))) F (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hg
    filter_upwards [hY.eventually (ball_mem_nhds x ha)] with i hi
    rw [map_smul,← smul_sub,norm_smul,norm_smul]
    refine (mul_le_mul_of_nonneg_left (hh x (mem_ball_self ha) _ hi) (norm_nonneg (t i))).trans ?_
    exact le_of_eq (by ring)
  have hd := he.add ((L.continuous.tendsto v).comp hv)
  simpa [Function.comp_def,L] using hd

def direction (d : ℝ) (Y : QuadField) := d⁻¹ • (Y-X_B (-d))
def firstQuad : QuadField := ⟨0,0,0,1,0,0,0,0,0,0,0,0⟩

lemma direction_base {d : ℝ} (hd : 0 < d) (Y : QuadField) :
    d⁻¹ • (Y-X_B 0) = direction d Y - firstQuad := by
  ext <;> simp [direction,firstQuad,X_B]
  field_simp
  ring

lemma direction_norm {d : ℝ} (hd : 0 < d) (Y : QuadField) :
    ‖direction d Y‖ = coeffDist d Y/d := by
  rw [direction,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hd).le,inv_mul_eq_div]
  rfl

variable {ι : Type*} {F : Filter ι} {U : Ultrafilter ι} {D : ι → ℝ}
  {Y : ι → QuadField} {Γ : ι → Fin 3 → Orbit} {r : ℝ}

lemma direction_limit (s : Family (U : Filter ι) D Y Γ)
    (h : Tendsto (fun i => coeffDist (D i) (Y i)/D i) (U : Filter ι) (𝓝 r)) :
    ∃ v, ‖v‖ = r ∧ Tendsto (fun i => direction (D i) (Y i)) (U : Filter ι) (𝓝 v) := by
  have hn : Tendsto (fun i => ‖direction (D i) (Y i)‖) (U : Filter ι) (𝓝 r) :=
    h.congr' (s.positive.mono fun _ hi => (direction_norm hi _).symm)
  have he : ∀ᶠ i in (U : Filter ι), direction (D i) (Y i) ∈ closedBall 0 (r+1) := by
    filter_upwards [hn.eventually (gt_mem_nhds (lt_add_one r))] with i hi
    rw [mem_closedBall,dist_zero_right]
    exact hi.le
  obtain ⟨v,_,hv⟩ := ultra_limit (isCompact_closedBall _ _) he
  exact ⟨v,tendsto_nhds_unique hv.norm hn,hv⟩

lemma Family.chart_limit (s : Family F D Y Γ) {v : QuadField}
    (hv : Tendsto (fun i => direction (D i) (Y i)) F (𝓝 v)) :
    Tendsto (fun i => (D i)⁻¹ • Radius.chart (Y i)) F
      (𝓝 (fderiv ℝ Radius.chart (X_B 0) (v-firstQuad))) := by
  have ht := (hv.sub_const firstQuad).congr'
    (s.positive.mono fun i hi => (direction_base hi (Y i)).symm)
  simpa using linear_limit chart_smooth s.field ht

end CrossZero.Distance
