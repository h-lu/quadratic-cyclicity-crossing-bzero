module

public import CrossZero.Interior

@[expose] public section

/-! The equilibrium branch through the origin in (x,y) coordinates,
and enclosure by every sufficiently high orbit. -/

noncomputable section
open Filter Set Topology
namespace CrossZero.Params

theorem surrounds_box :
    ∀ᶠ p : Params in 𝓝 0, ∀ Γ : Orbit, IsPeriodicOrbit p.field Γ → Above Γ 64 →
      ∀ z : Plane, |z.1| ≤ 2 → q z ∈ Icc (1/2) 2 → Surrounds Γ z := by
  have hR : (1:ℝ) ≤ 2 := by norm_num
  filter_upwards [escape hR,level_arcs hR] with p he ha Γ hΓ hh z hx hq
  have hh' : Above Γ (16*(2:ℝ)^2) := by rwa [show 16*(2:ℝ)^2 = 64 by norm_num]
  obtain ⟨hp,_,hv⟩ := he Γ hΓ hh'
  obtain ⟨γ,T,m,h⟩ := exists_upperStart hΓ hp
  obtain ⟨l,_,r,_,hl,hr,hlx,hrx,_⟩ := ha Γ hΓ hh' γ T m h _ hq
  obtain ⟨hl',hr'⟩ := abs_le.mp hx
  refine surrounds_of_filling hΓ hp ⟨_,h.1.mem l,_,h.1.mem r,hl,hr,
    hlx.le.trans hl',hr'.trans hrx.le⟩ ?_
  intro hz
  rcases hv _ hz hq with h|h <;> linarith [h.2]

def centreInterval : Set ℝ := Icc (3/4) (3/2)

lemma centre_pos {u : ℝ} (hu : u ∈ centreInterval) : 0 < u := by linarith [hu.1]

lemma continuous_revG : Continuous (fun z : Params × ℝ => z.1.revG z.2) := by
  unfold revG B k α b δ
  fun_prop

lemma centre_root :
    ∀ᶠ p : Params in 𝓝 0, ∃! t : ℝ, t ∈ centreInterval ∧ p.revG t = 0 := by
  have hl : ∀ᶠ p : Params in 𝓝 0, p.revG (3/4) < 0 := by
    have hc : Continuous (fun p : Params => p.revG (3/4)) :=
      by unfold revG B k α b δ; fun_prop
    exact hc.continuousAt.eventually_lt continuousAt_const (by norm_num [revG,B,k,α,b,δ])
  have hr : ∀ᶠ p : Params in 𝓝 0, 0 < p.revG (3/2) := by
    have hc : Continuous (fun p : Params => p.revG (3/2)) :=
      by unfold revG B k α b δ; fun_prop
    exact continuousAt_const.eventually_lt hc.continuousAt (by norm_num [revG,B,k,α,b,δ])
  have he : ∀ᶠ p : Params in 𝓝 0, ∀ t ∈ centreInterval, 0 < p.revSlope t := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    have hc : Continuous (fun z : Params × ℝ => z.1.revSlope z.2) := by
      unfold revSlope B α b δ
      fun_prop
    have he' : 0 < (0:Params).revSlope t := by
      simp [revSlope,B,α,b,δ]
      linarith [ht.1]
    exact continuousAt_const.eventually_lt (hc.continuousAt (x := ((0 : Params), t))) he'
  filter_upwards [hl,hr,he] with p h₁ h₂ h₃
  have hc : Continuous p.revG :=
    continuous_iff_continuousAt.mpr fun t => (p.revG_deriv t).continuousAt
  have hs : StrictMonoOn p.revG centreInterval := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hc.continuousOn
    intro t ht
    rw [(p.revG_deriv t).deriv]
    exact h₃ _ (interior_subset ht)
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc (show (3:ℝ)/4 ≤ 3/2 by norm_num)
    hc.continuousOn (show 0 ∈ Icc _ _ from ⟨h₁.le,h₂.le⟩)
  exact ⟨t,⟨ht,he⟩,fun u hu => hs.injOn hu.1 ht (hu.2.trans he.symm)⟩

def centreInv (p : Params) : ℝ := by
  classical
  exact if h : ∃ t ∈ centreInterval, p.revG t = 0 then h.choose else 1

lemma centreInv_spec :
    ∀ᶠ p : Params in 𝓝 0, p.centreInv ∈ centreInterval ∧ p.revG p.centreInv = 0 ∧
      ∀ t ∈ centreInterval, p.revG t = 0 → t = p.centreInv := by
  filter_upwards [centre_root] with p h
  unfold centreInv
  rw [dite_eq_left h.exists]
  exact ⟨h.exists.choose_spec.1,h.exists.choose_spec.2,
    fun t ht he => h.unique ⟨ht,he⟩ h.exists.choose_spec⟩

lemma centreInv_tendsto : Tendsto centreInv (𝓝 0) (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : ∀ᶠ p : Params in 𝓝 0, ∀ u ∈ centreInterval, p.revG u = 0 → dist u 1 < ε := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    by_cases h : t = 1
    · subst t
      filter_upwards [(continuous_snd (X := Params) (Y := ℝ)).continuousAt.eventually
        (Metric.ball_mem_nhds (1:ℝ) hε)] with z hz
      exact fun _ => hz
    · have hn : (0:Params).revG t ≠ 0 := by
        have ht' := centre_pos ht
        simp only [revG,B,k,α,b,δ,Prod.fst_zero,Prod.snd_zero]
        intro e
        have he' : t*(t-1) = 0 := by nlinarith
        exact h (sub_eq_zero.mp ((mul_eq_zero.mp he').resolve_left ht'.ne'))
      filter_upwards [continuous_revG.continuousAt.eventually_ne hn] with z hz
      exact fun h' => (hz h').elim
  filter_upwards [he,centreInv_spec] with p hp h
  exact hp _ h.1 h.2.1

def centralEq (p : Params) : Plane := upperTurn p.δ p.centreInv⁻¹

theorem centralEq_tendsto : Tendsto centralEq (𝓝 0) (𝓝 0) := by
  have hc : ContinuousAt (fun z : Params × ℝ => upperTurn z.1.δ z.2⁻¹) ((0:Params),1) := by
    unfold upperTurn δ
    fun_prop (disch := norm_num)
  have h := hc.tendsto.comp (tendsto_id.prodMk_nhds centreInv_tendsto)
  change Tendsto (fun p : Params => p.centralEq) _ (𝓝 ((0:ℝ),(0:ℝ)))
  simpa [centralEq,Function.comp_def,upperTurn,δ] using h

theorem centralEq_spec :
    ∀ᶠ p : Params in 𝓝 0, p.field.eval p.centralEq = 0 ∧
      ∀ z : Plane, (q z)⁻¹ ∈ centreInterval → p.field.eval z = 0 → z = p.centralEq := by
  filter_upwards [centreInv_spec] with p h
  have ht := inv_pos.mpr (centre_pos h.1)
  have hu : q p.centralEq = p.centreInv⁻¹ := q_upperTurn _ _
  have hv : speed p.δ p.centralEq = 0 := by
    rw [speed,hu]
    change -p.δ / p.centreInv⁻¹ * p.centreInv⁻¹ + p.δ = 0
    rw [div_mul_cancel₀ _ ht.ne',neg_add_cancel]
  constructor
  · apply Prod.ext
    · rw [on_turn p (hu.symm ▸ ht.ne') hv,hu]
      have he := revG_eq p ht
      rw [inv_inv,h.2.1] at he
      exact (div_eq_zero_iff.mp he.symm).resolve_right (by positivity)
    · rw [field,Y_eval]
      exact hv
  · intro z hz he
    have hq := inv_pos.mp (centre_pos hz)
    have hs : speed p.δ z = 0 := by
      rw [field,Y_eval] at he
      exact congrArg Prod.snd he
    have hx := on_turn p hq.ne' hs
    rw [he] at hx
    have hr : p.revG (q z)⁻¹ = 0 := by
      rw [revG_eq p hq,← hx]
      exact zero_div _
    exact eq_of_q_speed hq.ne' (by rw [hu,← h.2.2 _ hz hr,inv_inv]) (hs.trans hv.symm)

/-- The equilibrium selected by the equation of the field is enclosed
in the ordinary connected-component sense. -/
theorem surrounds_centre :
    ∀ᶠ p : Params in 𝓝 0, p.field.eval p.centralEq = 0 ∧
      ∀ Γ : Orbit, IsPeriodicOrbit p.field Γ → Above Γ 64 → Surrounds Γ p.centralEq := by
  have hx := (continuous_fst.continuousAt.tendsto.comp centralEq_tendsto).abs.eventually
    (gt_mem_nhds (show |(0:Plane).1| < 2 by norm_num))
  have hq := (continuous_q.continuousAt.tendsto.comp centralEq_tendsto).eventually
    (Ioo_mem_nhds (show 1/2 < q 0 by norm_num [q]) (show q 0 < 2 by norm_num [q]))
  filter_upwards [centralEq_spec,surrounds_box,hx,hq] with p he hs h₁ h₂
  exact ⟨he.1,fun Γ hΓ hh => hs Γ hΓ hh _ (le_of_lt h₁) (Ioo_subset_Icc_self h₂)⟩

end CrossZero.Params
