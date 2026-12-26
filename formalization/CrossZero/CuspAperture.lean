module

public import CrossZero.CuspScales

@[expose] public section

/-! A uniform exclusion of the coefficient and height faces of a fixed
box. The fourth root of the base norm is a convenient shrinking bound. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Cusp
open UpperArc Realization
variable {ι : Type*} {F : Filter ι} {U : Ultrafilter ι} {P : ι → Params}
    {u h L : ι → ℝ} {a β γ m : ℝ}

open Mixed
variable {p : Params}

def width (x : Space) : ℝ := Real.sqrt (Real.sqrt ‖x‖)

@[simp] lemma width_zero : width 0 = 0 := by simp [width]
@[fun_prop] lemma width_continuous : Continuous width := by unfold width;fun_prop

lemma width_small : Tendsto width (𝓝 0) (𝓝 0) := by
  simpa only [width_zero] using width_continuous.tendsto 0

lemma B_bound (p : Params) : |p.B| ≤ ‖base p‖ := by
  simp only [base,Prod.norm_def,Real.norm_eq_abs]
  exact le_max_left ..

lemma k_bound (p : Params) : |p.k| ≤ ‖base p‖ := by
  simp only [base,Prod.norm_def,Real.norm_eq_abs]
  exact le_trans (le_max_left ..) (le_max_right ..)

lemma α_bound (p : Params) : |p.α| ≤ ‖base p‖ := by
  simp only [base,Prod.norm_def,Real.norm_eq_abs]
  exact le_trans (le_max_right ..) (le_max_right ..)

lemma width_pos (hp : 0 < p.α) : 0 < width (base p) :=
  Real.sqrt_pos_of_pos (Real.sqrt_pos_of_pos ((abs_pos.mpr hp.ne').trans_le (α_bound p)))

lemma scaled_zero (s : Batch F P u)
    (hh : ∀ᶠ i in F, 0 < h i ∧ h i^2 ≤ ‖base (P i)‖) :
    Tendsto (fun i => h i/width (base (P i))) F (𝓝 0) := by
  have ht : Tendsto (fun i => width (base (P i))) F (𝓝 0) :=
    width_small.comp ((base_continuous.tendsto _).comp s.field)
  refine tendsto_const_nhds.squeeze' ht ?_ ?_
  · filter_upwards [s.row,hh] with i hr hi
    exact (div_pos hi.1 (width_pos hr.pos)).le
  filter_upwards [s.row,hh] with i hr hi
  rw [div_le_iff₀ (width_pos hr.pos),← sq,width,Real.sq_sqrt (Real.sqrt_nonneg _)]
  exact Real.le_sqrt_of_sq_le hi.2

lemma mul_scaled {z : ι → ℝ} (hh : ∀ᶠ i in F, 0 < h i)
    (hr : Tendsto (fun i => h i/width (base (P i))) F (𝓝 0))
    (hb : Tendsto (fun i => z i/h i) F (𝓝 β)) :
    Tendsto (fun i => z i/width (base (P i))) F (𝓝 0) := by
  have ht := hb.mul hr
  rw [mul_zero] at ht
  refine ht.congr' ?_
  filter_upwards [hh] with i hi
  exact div_mul_div_cancel₀ hi.ne'

def Tight (p : Params) (Q : ℝ) : Prop :=
  |p.b| < width (base p) ∧ |p.δ| < width (base p) ∧ Q⁻¹ < width (base p)

lemma Batch.tight_of_scale (s : Batch (U : Filter ι) P u)
    (e : Endpoint (U : Filter ι) P h u)
    (he : ∀ᶠ i in (U : Filter ι), h i ^ 2 ≤ ‖base (P i)‖) :
    ∀ᶠ i in (U : Filter ι), Tight (P i) (u i) := by
  have hdata : Tendsto h (U : Filter ι) (𝓝 0) ∧ (∀ᶠ i in (U : Filter ι), 0 < h i) ∧
      (∃ a, Tendsto (fun i => (P i).α/h i) (U : Filter ι) (𝓝 a)) ∧
      ∀ᶠ i in (U : Filter ι), (1:ℝ)/2 < h i ^ 2*u i := by
    rcases e with ⟨a,hi⟩|⟨_,hi⟩
    · exact ⟨hi.small,hi.pos,⟨a,hi.tilt⟩,hi.height.eventually (lt_mem_nhds (by norm_num))⟩
    exact ⟨hi.small,hi.pos,⟨1,hi.tilt⟩,hi.height.eventually (eventually_gt_atTop _)⟩
  obtain ⟨hs,hp,⟨a,ha⟩,ht⟩ := hdata
  have h₀ := scaled_zero s (hp.and he)
  have hα := mul_scaled hp h₀ ha
  have hb : Tendsto (fun i => (P i).b/width (base (P i))) (U : Filter ι) (𝓝 0) := by
    rcases s.bottom e with ⟨β,γ,hb,_⟩|⟨L,β,q⟩
    · exact mul_scaled hp h₀ hb
    apply mul_scaled q.pos _ q.slow
    apply scaled_zero s
    filter_upwards [q.positive] with i hi
    rw [← hi.2]
    exact ⟨hi.1,(le_abs_self _).trans (B_bound _)⟩
  have hd := signed_drift s.field hα hb (s.drift.mono fun _ hi => hi.simple.2)
  have hw : Tendsto (fun i => h i ^ 2/width (base (P i))) (U : Filter ι) (𝓝 0) := by
    have hh := h₀.mul hs
    rw [zero_mul] at hh
    exact hh.congr' (.of_forall fun i => by simp only [sq,div_mul_eq_mul_div])
  filter_upwards [hb.abs.eventually (gt_mem_nhds (by norm_num : |(0:ℝ)| < 1)),
    hd.abs.eventually (gt_mem_nhds (by norm_num : |(0:ℝ)| < 1)),
    hw.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),s.row,ht,
    s.height.eventually (eventually_gt_atTop 0)] with i hb' hd' hw' hr hi hu
  have hv := width_pos hr.pos
  rw [abs_div,abs_of_pos hv,div_lt_one hv] at hb' hd'
  refine ⟨hb',hd',?_⟩
  rw [inv_lt_iff_one_lt_mul₀ hu]
  rw [div_lt_iff₀ hv] at hw'
  nlinarith [mul_lt_mul_of_pos_right hw' hu]

theorem Batch.tight (s : Batch (U : Filter ι) P u) :
    ∀ᶠ i in (U : Filter ι), Tight (P i) (u i) := by
  rcases s.select with h|h
  · apply s.tight_of_scale (h := negScale P) (Or.inl h)
    filter_upwards with i
    exact (pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt
      ((neg_le_abs _).trans (k_bound (P i)))) 2).trans_eq (Real.sq_sqrt (norm_nonneg _))
  apply s.tight_of_scale (h := alphaScale P) (Or.inr ⟨rfl,h⟩)
  filter_upwards [s.row,h.small.eventually (gt_mem_nhds one_pos)] with i hi hh
  exact (pow_le_of_le_one hi.pos.le hh.le (by decide : (2:ℕ) ≠ 0)).trans
    ((le_abs_self _).trans (α_bound _))

theorem tight :
    ∀ᶠ v in (𝓝 (0:Params) ×ˢ (atTop : Filter ℝ)),
      Row v.1 ∧ Triple v.1 v.2 → Tight v.1 v.2 := by
  apply by_ultra_on
  intro U hU h
  exact Batch.tight (U := U) ⟨tendsto_fst.mono_left hU,tendsto_snd.mono_left hU,
    h.mono fun _ hi => hi.1,h.mono fun _ hi => hi.2⟩

end CrossZero.Cusp
