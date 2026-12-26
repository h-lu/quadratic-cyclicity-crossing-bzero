module

public import CrossZero.OrbitArcs

@[expose] public section

/-! The high sector of a *fixed* field. In reciprocal height the sign
test is a quartic whose derivative is strictly negative on a common
interval. All smallness statements concern the ordinary parameter space. -/

noncomputable section
open Set Filter Topology
namespace CrossZero

abbrev Params := ℝ × ℝ × ℝ × ℝ × ℝ

namespace Params

abbrev B (p : Params) := p.1
abbrev k (p : Params) := p.2.1
abbrev α (p : Params) := p.2.2.1
abbrev b (p : Params) := p.2.2.2.1
abbrev δ (p : Params) := p.2.2.2.2
def field (p : Params) := Y p.B p.k p.α p.b p.δ
def Gq (p : Params) := G p.B p.k p.α p.b p.δ
def norm₂ (p : Params) := Real.sqrt (p.B^2 + p.k^2 + p.α^2 + p.b^2 + p.δ^2)
def n (p : Params) := bound p.B p.k p.α

@[simp] theorem field_zero : (0 : Params).field = X_B 0 := Y_zero _
@[simp] theorem norm₂_zero : (0 : Params).norm₂ = 0 := by simp [norm₂,B,k,α,b,δ]

theorem norm₂_continuous : Continuous norm₂ := by
  unfold norm₂ B k α b δ
  fun_prop

theorem eventually_small : ∀ᶠ p : Params in 𝓝 0, small p.B p.k p.α p.b p.δ := by
  filter_upwards [norm₂_continuous.continuousAt.eventually
    (gt_mem_nhds (show norm₂ 0 < 1/16 by rw [norm₂_zero]; norm_num))] with p hp
  exact small_of_norm hp

theorem field_continuous : Continuous field := by
  apply QuadField.toFinCLE.toHomeomorph.isInducing.continuous_iff.mpr
  apply continuous_pi
  intro i
  change Continuous (fun p : Params => QuadField.toFin (field p) i)
  fin_cases i <;> simp [QuadField.toFin,field,Y,chartField,B,k,α,b,δ] <;> fun_prop

/-- G evaluated on the graph of zero q-velocity. -/
theorem on_turn (p : Params) {z : Plane} (hq : q z ≠ 0) (hz : speed p.δ z = 0) :
    (p.field.eval z).1 = p.Gq (q z) := by
  have he : z.1 = -p.δ / q z :=
    (eq_div_iff hq).mpr (eq_neg_of_add_eq_zero_left hz)
  rw [field,Y_eval]
  simp only [Gq,G,he]
  field_simp
  ring

def revG (p : Params) (t : ℝ) : ℝ :=
  -p.k - t + (1 - p.α*p.δ)*t^2 - p.b*p.δ*t^3 + p.B*p.δ^2*t^4

def revSlope (p : Params) (t : ℝ) : ℝ :=
  -1 + 2*(1 - p.α*p.δ)*t - 3*p.b*p.δ*t^2 + 4*p.B*p.δ^2*t^3

lemma revG_eq (p : Params) {u : ℝ} (hu : 0 < u) : p.revG u⁻¹ = p.Gq u / u^2 := by
  unfold revG Gq G
  field_simp
  ring

lemma revG_deriv (p : Params) (t : ℝ) : HasDerivAt p.revG (p.revSlope t) t := by
  have h := hasDerivAt_id' t
  have h₂ := (h.pow 2).const_mul (1 - p.α*p.δ)
  have h₃ := (h.pow 3).const_mul (p.b*p.δ)
  have h₄ := (h.pow 4).const_mul (p.B*p.δ^2)
  refine (((((hasDerivAt_const t (-p.k)).sub h).add h₂).sub h₃).add h₄).congr_deriv ?_
  simp only [revSlope]
  norm_num
  ring

theorem eventually_revG : ∀ᶠ p : Params in 𝓝 0, StrictAntiOn p.revG (Icc 0 (1/4)) := by
  have he : ∀ᶠ p : Params in 𝓝 0, ∀ t ∈ Icc (0:ℝ) (1/4), p.revSlope t < 0 := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    have hc : Continuous (fun z : Params × ℝ => z.1.revSlope z.2) := by
      unfold revSlope B α b δ
      fun_prop
    have he' : (0:Params).revSlope t < 0 := by
      simp [revSlope,B,α,b,δ]
      linarith [ht.2]
    exact (hc.continuousAt (x := ((0 : Params), t))).eventually_lt continuousAt_const he'
  filter_upwards [he] with p hp
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
  · exact (continuous_iff_continuousAt.mpr fun t => (p.revG_deriv t).continuousAt).continuousOn
  · intro t ht
    rw [(p.revG_deriv t).deriv]
    exact hp t (interior_subset ht)

theorem high_negative {p : Params} (hp : StrictAntiOn p.revG (Icc 0 (1/4)))
    {u Q : ℝ} (hu : 4 ≤ u) (huQ : u ≤ Q) (hQ : p.Gq Q < 0) : p.Gq u < 0 := by
  have hu0 : 0 < u := by linarith
  have hQ0 := hu0.trans_le huQ
  have hu' : u⁻¹ ≤ (1:ℝ)/4 := by rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) hu
  have hle : Q⁻¹ ≤ u⁻¹ := by simpa only [one_div] using one_div_le_one_div_of_le hu0 huQ
  have hs := hp.antitoneOn ⟨by positivity, hle.trans hu'⟩ ⟨by positivity,hu'⟩ hle
  rw [revG_eq p hu0,revG_eq p hQ0] at hs
  have hn := hs.trans_lt (div_neg_of_neg_of_pos hQ (sq_pos_of_pos hQ0))
  exact (div_lt_iff₀ (sq_pos_of_pos hu0)).mp hn |>.trans_eq (zero_mul _)

/-- Below every positive high periodic orbit the minimum is below four. -/
theorem low_min {p : Params} (hp : StrictAntiOn p.revG (Icc 0 (1/4))) {Γ : Orbit}
    (hΓ : IsPeriodicOrbit p.field Γ) (hpos : ∀ z ∈ Γ, 0 < q z)
    {z : Plane} (hz : z ∈ Γ) (hm : IsMinOn q Γ z) : q z < 4 := by
  obtain ⟨w,hw,hmax⟩ := (periodicOrbit_isCompact hΓ).exists_isMaxOn hΓ.nonempty
    continuous_q.continuousOn
  have hneg := (regular_abs_turn hΓ hw (fun v hv => by
    rw [abs_of_pos (hpos v hv),abs_of_pos (hpos w hw)]
    exact hmax hv)).2
  have hright := lower_turn_regular hΓ hz (hpos z hz) hm
  change (p.field.eval w).1 < 0 at hneg
  change 0 < (p.field.eval z).1 at hright
  rw [on_turn p (hpos w hw).ne' (q_turn_eq hΓ hw (.inl hmax))] at hneg
  rw [on_turn p (hpos z hz).ne' (q_turn_eq hΓ hz (.inr hm))] at hright
  by_contra! hu
  exact hright.not_ge (high_negative hp hu (hm hw) hneg).le

end Params
end CrossZero
