module

public import CrossZero.Enclosure

@[expose] public section

/-! Lemma 5 with its field, orbit, tube and Hausdorff quantifiers.
The filter formulation includes ordinary sequences. -/

noncomputable section
open Set Filter Topology
namespace CrossZero

def Qmax (Γ : Orbit) : ℝ := sSup (q '' Γ)

variable {p : Params} {Γ : Orbit} {X : QuadField}

lemma IsPeriodicOrbit.max_spec (hΓ : IsPeriodicOrbit X Γ) :
    ∃ z ∈ Γ, q z = Qmax Γ ∧ IsMaxOn q Γ z := by
  obtain ⟨z,hz,hm⟩ := (periodicOrbit_isCompact hΓ).exists_isMaxOn hΓ.nonempty
    continuous_q.continuousOn
  have h : IsGreatest (q '' Γ) (q z) := by
    refine ⟨mem_image_of_mem _ hz,?_⟩
    rintro _ ⟨w,hw,rfl⟩
    exact hm hw
  exact ⟨z,hz,h.csSup_eq.symm,hm⟩

lemma IsPeriodicOrbit.above_iff (hΓ : IsPeriodicOrbit X Γ) {M : ℝ} :
    Above Γ M ↔ M < Qmax Γ := by
  obtain ⟨z,hz,he,hm⟩ := hΓ.max_spec
  rw [← he]
  exact ⟨fun ⟨_,hw,h⟩ => h.trans_le (hm hw),fun h => ⟨_,hz,h⟩⟩

lemma IsPeriodicOrbit.max_unique (hΓ : IsPeriodicOrbit p.field Γ) :
    ∃! z, z ∈ Γ ∧ q z = Qmax Γ := by
  obtain ⟨z,hz,he,hm⟩ := hΓ.max_spec
  refine ⟨z,⟨hz,he⟩,?_⟩
  rintro w ⟨hw,he'⟩
  have heq := he'.trans he.symm
  have hm' : IsMaxOn q Γ w := fun _ h => (hm h).trans_eq heq.symm
  exact (eq_upperTurn hΓ hw hm').trans (by rw [heq,← eq_upperTurn hΓ hz hm])

lemma IsMinimalPeriodParam.unique_time {γ : ℝ → Plane} {T : ℝ} (h : IsMinimalPeriodParam X Γ γ T)
    {P : Plane → Prop} (hu : ∃! z, z ∈ Γ ∧ P z) :
    ∃! t, t ∈ Ico 0 T ∧ P (γ t) := by
  obtain ⟨z,⟨hz,hz'⟩,huniq⟩ := hu
  obtain ⟨t,ht,rfl⟩ := h.cover hz
  exact ⟨t,⟨ht,hz'⟩,fun u hu => minimalPeriod_injOn h hu.1 ht (huniq _ ⟨h.mem u,hu.2⟩)⟩

namespace Params

theorem norm_le_field (p : Params) : ‖p‖ ≤ 2 * ‖p.field - X_B 0‖ := by
  have he := Y_dist_sq p.B p.k p.α p.b p.δ 0
  rw [sub_zero] at he
  change ‖p.field - X_B 0‖ ^ 2 = _ at he
  simp only [Prod.norm_def,Real.norm_eq_abs,max_le_iff]
  change |p.B| ≤ _ ∧ |p.k| ≤ _ ∧ |p.α| ≤ _ ∧ |p.b| ≤ _ ∧ |p.δ| ≤ _
  have h1 := sq_nonneg (p.b+p.α)
  have h2 := sq_nonneg (p.b+2*p.α)
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs,mul_pow,he]
    nlinarith [sq_nonneg p.B,sq_nonneg p.k,sq_nonneg p.α,sq_nonneg p.b,sq_nonneg p.δ]

theorem tendsto_of_field {ι : Type*} {l : Filter ι} {p : ι → Params}
    (h : Tendsto (fun i => (p i).field) l (𝓝 (X_B 0))) : Tendsto p l (𝓝 0) := by
  have hh := (tendsto_iff_norm_sub_tendsto_zero.mp h).const_mul 2
  rw [mul_zero] at hh
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
    (fun i => norm_nonneg _) (fun i => norm_le_field _)

theorem capture_tendsto {ι : Type*} {l : Filter ι} {p : ι → Params} {Γ : ι → Orbit}
    (hp : Tendsto p l (𝓝 0)) (hΓ : ∀ᶠ i in l, IsPeriodicOrbit (p i).field (Γ i))
    {ρ : ι → ℝ} (hr : Tendsto ρ l (𝓝 0)) (ht : ∀ᶠ i in l, InTube H (ρ i) (Γ i)) :
    (∀ᶠ i in l, ∀ z ∈ Γ i, 0 < q z) ∧ Tendsto (fun i => Qmax (Γ i)) l atTop := by
  have aux (M : ℝ) : ∀ᶠ i in l, (∀ z ∈ Γ i, 0 < q z) ∧ M ≤ Qmax (Γ i) := by
    have hM := le_max_right M (0:ℝ)
    filter_upwards [hp.eventually eventually_small,hΓ,ht,
      hr.eventually (gt_mem_nhds (captureRadius_pos hM))] with i hs hi ht' hr'
    have hu : InTube H (captureRadius (max M 0)) (Γ i) :=
      fun _ hz => lt_trans (ht' hz) hr'
    obtain ⟨hpos,Q,hQ,hmem,_⟩ := capture hM hs hi hu
    refine ⟨hpos,((hi.above_iff (M := M)).mp ⟨_,hmem,?_⟩).le⟩
    rw [q_upperTurn]
    exact (le_max_left _ _).trans_lt hQ
  exact ⟨(aux 0).mono fun _ h => h.1,Filter.tendsto_atTop.mpr fun M =>
    (aux M).mono fun _ h => h.2⟩

end Params

/-- Lemma 5 of the frozen text. The final two quantifiers count actual
times in any minimal parametrization, irrespective of its starting point. -/
theorem lemma5 {ι : Type*} {l : Filter ι} {p : ι → Params} {Γ : ι → Orbit}
    (hf : Tendsto (fun i => (p i).field) l (𝓝 (X_B 0)))
    (hΓ : ∀ᶠ i in l, IsPeriodicOrbit (p i).field (Γ i)) :
    (∀ ρ : ι → ℝ, Tendsto ρ l (𝓝 0) → (∀ᶠ i in l, InTube H (ρ i) (Γ i)) →
      (∀ᶠ i in l, ∀ z ∈ Γ i, 0 < q z) ∧ Tendsto (fun i => Qmax (Γ i)) l atTop) ∧
    (Tendsto (fun i => Qmax (Γ i)) l atTop →
      Tendsto (fun i => cycleHausdorffDist (Γ i) H) l (𝓝 0) ∧
      Tendsto (fun i => (p i).centralEq) l (𝓝 0) ∧
      ∀ᶠ i in l, (p i).field.eval (p i).centralEq = 0 ∧
        (∀ z : Plane, (q z)⁻¹ ∈ Params.centreInterval → (p i).field.eval z = 0 →
          z = (p i).centralEq) ∧
        Surrounds (Γ i) (p i).centralEq ∧
        (∃! z, z ∈ Γ i ∧ q z = Qmax (Γ i)) ∧ (∃! z, z ∈ Γ i ∧ Bottom z) ∧
        ∀ γ T, IsMinimalPeriodParam (p i).field (Γ i) γ T →
          (∃! t, t ∈ Ico 0 T ∧ q (γ t) = Qmax (Γ i)) ∧ (∃! t, t ∈ Ico 0 T ∧ Bottom (γ t))) := by
  have hp := Params.tendsto_of_field hf
  refine ⟨fun _ => Params.capture_tendsto hp hΓ,?_⟩
  intro hq
  have hh (M : ℝ) : ∀ᶠ i in l, Above (Γ i) M := by
    filter_upwards [hΓ,hq.eventually (eventually_gt_atTop M)] with i hi h
    exact hi.above_iff.mpr h
  refine ⟨Params.tendsto_high hp hΓ hh,Params.centralEq_tendsto.comp hp,?_⟩
  filter_upwards [hΓ,hh 64,hp.eventually Params.surrounds_centre,
    hp.eventually Params.centralEq_spec,hp.eventually Params.bottom_unique] with i hi h hc hs hb
  have hbot := (hb _ hi h).1
  exact ⟨hc.1,hs.2,hc.2 _ hi h,hi.max_unique,hbot,
    fun _ _ hγ => ⟨hγ.unique_time (P := fun z => q z = Qmax (Γ i)) hi.max_unique,
      hγ.unique_time hbot⟩⟩

end CrossZero
