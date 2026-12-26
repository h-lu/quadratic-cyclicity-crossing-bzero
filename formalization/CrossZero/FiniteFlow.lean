module

public import CrossZero.Reuse.Flow

@[expose] public section

/-! Finite-order version of the local solution operator, adapted from
Haibo Lu's CrossBHalf/Flow.lean. See REUSE.md. -/
noncomputable section
open Filter MeasureTheory Metric Set Topology
open scoped ContDiff NNReal Topology
namespace CrossZero.Fiber

structure FiniteSolution (n : ℕ) {Λ E : Type}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (a b : ℝ) (f : Λ × E → E) (U : Set (Λ × E)) (lam₀ : Λ) (x₀ : E) (u₀ : ℝ → E) where
  solMap : Λ × E → C(Set.Icc a b, E)
  contDiff_solMap : ContDiffAt ℝ (n+1 : ℕ) solMap (lam₀, x₀)
  solMap_self : ∀ t : Set.Icc a b, solMap (lam₀, x₀) t = u₀ t
  solMap_mem : ∀ᶠ p in 𝓝 (lam₀, x₀), ∀ t : Set.Icc a b, (p.1, solMap p t) ∈ U
  solMap_zero : ∀ᶠ p in 𝓝 (lam₀, x₀), ∀ ha : a ≤ 0, ∀ hb : 0 ≤ b, solMap p ⟨0, ha, hb⟩ = p.2
  solMap_integral : ∀ᶠ p in 𝓝 (lam₀, x₀), ∀ (ha : a ≤ 0) (hb : 0 ≤ b) (t : Set.Icc a b),
    solMap p t = p.2 + ∫ s in (0 : ℝ)..(t : ℝ), f (p.1, solMap p (clampIcc a b (ha.trans hb) s))
  solMap_derivWithin : ∀ᶠ p in 𝓝 (lam₀, x₀), ∀ (hab : a ≤ b) (t : Set.Icc a b),
    HasDerivWithinAt (fun s => solMap p (clampIcc a b hab s)) (f (p.1, solMap p t)) (Set.Icc a b) t

lemma exists_finiteSolution {n : ℕ} {Λ E : Type}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    {f : Λ × E → E} {U : Set (Λ × E)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ (n+1 : ℕ) f U)
    {lam₀ : Λ} {x₀ : E} {u₀ : ℝ → E}
    (hu₀_mem : ∀ t ∈ Set.Icc a b, (lam₀, u₀ t) ∈ U)
    (hu₀_zero : u₀ 0 = x₀)
    (hu₀_ode : ∀ t ∈ Set.Icc a b, HasDerivWithinAt u₀ (f (lam₀, u₀ t)) (Set.Icc a b) t) :
    Nonempty (FiniteSolution n a b f U lam₀ x₀ u₀) := by
  have hab : a ≤ b := ha.trans hb
  have hu₀_cont : ContinuousOn u₀ (Set.Icc a b) := fun t ht => (hu₀_ode t ht).continuousWithinAt
  let u₀C : C(Set.Icc a b, E) :=
    { toFun := fun t => u₀ t
      continuous_toFun := continuousOn_iff_continuous_domRestrict.1 hu₀_cont }
  have hu₀C_eq : ∀ t : Set.Icc a b, u₀C t = u₀ t := fun _ => rfl
  let projLamU : (Λ × E) × C(Set.Icc a b, E) →L[ℝ] Λ × C(Set.Icc a b, E) :=
    ((ContinuousLinearMap.fst ℝ Λ E).comp (ContinuousLinearMap.fst ℝ (Λ × E) C(Set.Icc a b, E))).prod
      (ContinuousLinearMap.snd ℝ (Λ × E) C(Set.Icc a b, E))
  let projX : (Λ × E) × C(Set.Icc a b, E) →L[ℝ] E :=
    (ContinuousLinearMap.snd ℝ Λ E).comp (ContinuousLinearMap.fst ℝ (Λ × E) C(Set.Icc a b, E))
  let projU : (Λ × E) × C(Set.Icc a b, E) →L[ℝ] C(Set.Icc a b, E) :=
    ContinuousLinearMap.snd ℝ (Λ × E) C(Set.Icc a b, E)
  let Φ : (Λ × E) × C(Set.Icc a b, E) → C(Set.Icc a b, E) :=
    fun p => projU p - constCLM (Set.Icc a b) (projX p) -
      volterraInt ha hb (nemytskiiMap f (projLamU p))
  have : Nonempty (Set.Icc a b) := ⟨⟨0, ha, hb⟩⟩
  have hN_eq : ∀ᶠ q in 𝓝 (lam₀, u₀C), ∀ t : Set.Icc a b, nemytskiiMap f q t = f (q.1, q.2 t) := by
    refine nemytskiiMap_eventuallyEq_of_continuous (K := Set.Icc a b) (f := f) (lam₀ := lam₀) (u₀ := u₀C)
      fun t => ⟨U, hU.mem_nhds (hu₀_mem t t.2), hf.continuousOn⟩
  have hN_cd : ContDiffAt ℝ (n+1 : ℕ) (nemytskiiMap f) (lam₀, u₀C) :=
    contDiffAt_nemytskii_nat (n+1) _ f lam₀ u₀C
      (fun t => hf.contDiffAt (hU.mem_nhds (hu₀_mem t t.2))) hN_eq
  have hΦ_cd : ContDiffAt ℝ (n+1 : ℕ) Φ ((lam₀, x₀), u₀C) := by
    have h1 : ContDiffAt ℝ (n+1 : ℕ) projU ((lam₀, x₀), u₀C) := by fun_prop
    have h2 : ContDiffAt ℝ (n+1 : ℕ) (fun p => constCLM (Set.Icc a b) (projX p)) ((lam₀, x₀), u₀C) := by
      fun_prop
    have h3 : ContDiffAt ℝ (n+1 : ℕ)
        (fun p => volterraInt ha hb (nemytskiiMap f (projLamU p))) ((lam₀, x₀), u₀C) := by
      have hc1 : ContDiffAt ℝ (n+1 : ℕ) (fun p => nemytskiiMap f (projLamU p)) ((lam₀, x₀), u₀C) :=
        hN_cd.comp ((lam₀, x₀), u₀C) projLamU.contDiff.contDiffAt
      exact (volterraInt ha hb).contDiff.contDiffAt.comp ((lam₀, x₀), u₀C) hc1
    exact (h1.sub h2).sub h3
  have hN_fderiv : HasFDerivAt (nemytskiiMap f)
      (applyProdL (Set.Icc a b) Λ E E (nemytskiiMap (fderiv ℝ f) (lam₀, u₀C))) (lam₀, u₀C) :=
    hasFDerivAt_nemytskii (fun t => (hf.contDiffAt (hU.mem_nhds (hu₀_mem t t.2))).of_le (by simp)) hN_eq
  let L : ((Λ × E) × C(Set.Icc a b, E)) →L[ℝ] C(Set.Icc a b, E) :=
    projU - (constCLM (Set.Icc a b)).comp projX -
      ((volterraInt ha hb).comp (applyProdL (Set.Icc a b) Λ E E
        (nemytskiiMap (fderiv ℝ f) (lam₀, u₀C)))).comp projLamU
  have hΦ_fderiv : HasFDerivAt Φ L ((lam₀, x₀), u₀C) := by
    have h1 : HasFDerivAt projU projU ((lam₀, x₀), u₀C) := projU.hasFDerivAt
    have h2 : HasFDerivAt (fun p => constCLM (Set.Icc a b) (projX p))
        ((constCLM (Set.Icc a b)).comp projX) ((lam₀, x₀), u₀C) :=
      (constCLM (Set.Icc a b) |>.comp projX).hasFDerivAt
    have h3 : HasFDerivAt (fun p => volterraInt ha hb (nemytskiiMap f (projLamU p)))
        (((volterraInt ha hb).comp (applyProdL (Set.Icc a b) Λ E E
          (nemytskiiMap (fderiv ℝ f) (lam₀, u₀C)))).comp projLamU) ((lam₀, x₀), u₀C) := by
      have h3a : HasFDerivAt (fun p => nemytskiiMap f (projLamU p))
          ((applyProdL (Set.Icc a b) Λ E E
            (nemytskiiMap (fderiv ℝ f) (lam₀, u₀C))).comp projLamU) ((lam₀, x₀), u₀C) :=
        hN_fderiv.comp (g := nemytskiiMap f) ((lam₀, x₀), u₀C) projLamU.hasFDerivAt
      exact (volterraInt ha hb).hasFDerivAt.comp ((lam₀, x₀), u₀C) h3a
    exact (h1.sub h2).sub h3
  have hL_eq : fderiv ℝ Φ ((lam₀, x₀), u₀C) = L := hΦ_fderiv.fderiv
  have hDf_raw_cont : Continuous fun t : Set.Icc a b => fderiv ℝ f (lam₀, u₀C t) := by
    rw [continuous_iff_continuousAt]
    intro t
    have hcd : ContDiffAt ℝ (1 : ℕ∞ω) f (lam₀, u₀C t) :=
      (hf.contDiffAt (hU.mem_nhds (hu₀_mem t t.2))).of_le (by simp)
    have hcat : ContinuousAt (fderiv ℝ f) (lam₀, u₀C t) :=
      (hcd.fderiv_right (m := 0) (by simp)).continuousAt
    exact hcat.comp (g := fderiv ℝ f) (f := fun t : Set.Icc a b => (lam₀, u₀C t))
      (continuous_const.prodMk u₀C.continuous).continuousAt
  have hDf_cont : Continuous fun t : Set.Icc a b =>
      (fderiv ℝ f (lam₀, u₀C t)).comp (ContinuousLinearMap.inr ℝ Λ E) :=
    (isBoundedBilinearMap_comp.isBoundedLinearMap_left
      (ContinuousLinearMap.inr ℝ Λ E)).toContinuousLinearMap.continuous.comp hDf_raw_cont
  let A_lin : C(Set.Icc a b, E →L[ℝ] E) :=
    { toFun := fun t => (fderiv ℝ f (lam₀, u₀C t)).comp (ContinuousLinearMap.inr ℝ Λ E)
      continuous_toFun := hDf_cont }
  have hL_inr : fderiv ℝ Φ ((lam₀, x₀), u₀C) ∘L ContinuousLinearMap.inr ℝ (Λ × E) C(Set.Icc a b, E) =
      ContinuousLinearMap.id ℝ C(Set.Icc a b, E) - volterraInt ha hb ∘L mulCLM A_lin := by
    rw [hL_eq]
    refine ContinuousLinearMap.ext fun w => ContinuousMap.ext fun t => ?_
    have hDf_at : ∀ s : Set.Icc a b,
        nemytskiiMap (fderiv ℝ f) (lam₀, u₀C) s = fderiv ℝ f (lam₀, u₀C s) := by
      intro s; simp [nemytskiiMap, hDf_raw_cont]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      sub_apply, ContinuousLinearMap.id_apply, L, projU, projX, projLamU,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.prod_apply,
      ContinuousMap.sub_apply, map_zero, sub_zero]
    congr 1
    congr 1
    congr 1
    refine ContinuousMap.ext fun s => ?_
    rw [mulCLM_apply, applyProdL_apply, applyProdCLM_apply, hDf_at s]
    rfl
  have hInv : (fderiv ℝ Φ ((lam₀, x₀), u₀C) ∘L ContinuousLinearMap.inr ℝ (Λ × E) C(Set.Icc a b, E)).IsInvertible := by
    rw [hL_inr]
    exact isInvertible_id_sub_volterra_mul ha hb A_lin
  have hpn : ((n+1 : ℕ) : ℕ∞ω) ≠ 0 := by simp
  let S : Λ × E → C(Set.Icc a b, E) := hΦ_cd.implicitFunction hpn hInv
  have hS_cd : ContDiffAt ℝ (n+1 : ℕ) S (lam₀, x₀) :=
    hΦ_cd.contDiffAt_implicitFunction hpn hInv
  have hS_self : S (lam₀, x₀) = u₀C :=
    hΦ_cd.implicitFunction_apply_self hpn hInv
  have hΦ_zero : Φ ((lam₀, x₀), u₀C) = 0 := by
    ext t
    have hN_at : ∀ s : Set.Icc a b, nemytskiiMap f (lam₀, u₀C) s = f (lam₀, u₀C s) :=
      hN_eq.self_of_nhds
    have hsub_int : ∫ s in (0 : ℝ)..(t : ℝ), f (lam₀, u₀C (clampIcc a b hab s)) = u₀ t - u₀ 0 := by
      refine intervalIntegral.integral_eq_sub_of_hasDeriv_right ?_ ?_ ?_
      · exact hu₀_cont.mono (Set.uIcc_subset_Icc ⟨ha, hb⟩ t.2)
      · intro s hs
        have hs_Ioo : s ∈ Set.Ioo a b :=
          ⟨(le_min ha t.2.1).trans_lt hs.1, hs.2.trans_le (max_le hb t.2.2)⟩
        have hIcc_nhd : Set.Icc a b ∈ 𝓝 s := Icc_mem_nhds hs_Ioo.1 hs_Ioo.2
        have hderiv_s : HasDerivAt u₀ (f (lam₀, u₀ s)) s :=
          (hu₀_ode s ⟨hs_Ioo.1.le, hs_Ioo.2.le⟩).hasDerivAt hIcc_nhd
        have hclamp_s : u₀C (clampIcc a b hab s) = u₀ s := by
          rw [hu₀C_eq, clampIcc_of_mem hab ⟨hs_Ioo.1.le, hs_Ioo.2.le⟩]
        rw [hclamp_s]
        exact hderiv_s.hasDerivWithinAt
      · have hf_cont_R : Continuous fun s : ℝ => f (lam₀, u₀C (clampIcc a b hab s)) :=
          hf.continuousOn.comp_continuous
            (continuous_const.prodMk (u₀C.continuous.comp (continuous_clampIcc a b hab)))
            (fun s => hu₀_mem _ (clampIcc a b hab s).2)
        exact hf_cont_R.intervalIntegrable 0 t
    dsimp only [Φ, ContinuousMap.sub_apply, projU, projX, projLamU,
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst', ContinuousLinearMap.comp_apply,
      constCLM_apply, ContinuousMap.zero_apply, volterraInt_apply]
    have hvol_eq : (∫ s in (0 : ℝ)..(t : ℝ), nemytskiiMap f (lam₀, u₀C) (clampIcc a b hab s)) =
        ∫ s in (0 : ℝ)..(t : ℝ), f (lam₀, u₀C (clampIcc a b hab s)) := by
      refine intervalIntegral.integral_congr fun s _ => hN_at _
    change u₀C t - x₀ - ∫ s in (0 : ℝ)..(t : ℝ), nemytskiiMap f (lam₀, u₀C) (clampIcc a b hab s) = 0
    rw [hvol_eq, hsub_int, hu₀_zero, hu₀C_eq t]
    abel
  have hS_imp : ∀ᶠ p in 𝓝 (lam₀, x₀), Φ (p, S p) = 0 := by
    filter_upwards [hΦ_cd.eventually_apply_implicitFunction hpn hInv] with p hp
    rwa [hΦ_zero] at hp
  have hS_pair_tend : Tendsto (fun p : Λ × E => (p.1, S p)) (𝓝 (lam₀, x₀)) (𝓝 (lam₀, u₀C)) := by
    have h0 : ContinuousAt (fun p : Λ × E => (p.1, S p)) (lam₀, x₀) :=
      continuousAt_fst.prodMk hS_cd.continuousAt
    simpa [hS_self] using h0.tendsto
  have hS_N_eq : ∀ᶠ p in 𝓝 (lam₀, x₀), ∀ t : Set.Icc a b, nemytskiiMap f (p.1, S p) t = f (p.1, S p t) :=
    hS_pair_tend.eventually hN_eq
  have hS_mem : ∀ᶠ p in 𝓝 (lam₀, x₀), ∀ t : Set.Icc a b, (p.1, S p t) ∈ U := by
    have hcov : ∀ t : Set.Icc a b, ∃ r > 0, Metric.ball (lam₀, u₀C t) r ⊆ U := fun t =>
      Metric.isOpen_iff.1 hU (lam₀, u₀C t) (hu₀_mem t t.2)
    choose r hr_pos hr_sub using hcov
    have hS_compact : IsCompact (Set.range fun t : Set.Icc a b => (lam₀, u₀C t)) :=
      isCompact_range (continuous_const.prodMk u₀C.continuous)
    obtain ⟨s, hs⟩ := hS_compact.elim_finite_subcover
      (fun t : Set.Icc a b => Metric.ball (lam₀, u₀C t) (r t / 2))
      (fun _ => Metric.isOpen_ball)
      (fun z ⟨t, ht⟩ => Set.mem_iUnion.2 ⟨t, ht ▸ Metric.mem_ball_self (half_pos (hr_pos t))⟩)
    have hs_ne : s.Nonempty := by
      obtain ⟨t, ht, _⟩ := Set.mem_iUnion₂.1 (hs ⟨⟨0, ha, hb⟩, rfl⟩)
      exact ⟨t, ht⟩
    set δ : ℝ := s.inf' hs_ne (fun t => r t / 2)
    have hδ : 0 < δ := by rw [Finset.lt_inf'_iff]; intro t _; exact half_pos (hr_pos t)
    filter_upwards [hS_pair_tend.eventually (Metric.ball_mem_nhds (lam₀, u₀C) hδ)] with p hp t
    obtain ⟨i, hi_mem, hi_ball⟩ := Set.mem_iUnion₂.1 (hs ⟨t, rfl⟩)
    have hdp : dist (p.1, S p t) (lam₀, u₀C t) ≤ dist (p.1, S p) (lam₀, u₀C) := by
      rw [Prod.dist_eq, Prod.dist_eq]
      exact max_le (le_max_left _ _) ((ContinuousMap.dist_apply_le_dist t).trans (le_max_right _ _))
    have hmem : (p.1, S p t) ∈ Metric.ball (lam₀, u₀C i) (r i) := calc
      dist (p.1, S p t) (lam₀, u₀C i)
          ≤ dist (p.1, S p t) (lam₀, u₀C t) + dist (lam₀, u₀C t) (lam₀, u₀C i) := dist_triangle _ _ _
      _ < δ + r i / 2 := add_lt_add (hdp.trans_lt hp) hi_ball
      _ ≤ r i / 2 + r i / 2 := by gcongr; exact Finset.inf'_le (fun j => r j / 2) hi_mem
      _ = r i := add_halves (r i)
    exact hr_sub i hmem
  have hS_int : ∀ᶠ p in 𝓝 (lam₀, x₀), ∀ (ha' : a ≤ 0) (hb' : 0 ≤ b) (t : Set.Icc a b),
      S p t = p.2 + ∫ s in (0 : ℝ)..(t : ℝ), f (p.1, S p (clampIcc a b (ha'.trans hb') s)) := by
    filter_upwards [hS_imp, hS_N_eq] with p hp hNp ha' hb' t
    have ht0 := congrArg (fun u : C(Set.Icc a b, E) => u t) hp
    change S p t - p.2 - ∫ s in (0 : ℝ)..(t : ℝ), nemytskiiMap f (p.1, S p) (clampIcc a b hab s) = 0 at ht0
    have hvol : (∫ s in (0 : ℝ)..(t : ℝ), nemytskiiMap f (p.1, S p) (clampIcc a b hab s)) =
        ∫ s in (0 : ℝ)..(t : ℝ), f (p.1, S p (clampIcc a b (ha'.trans hb') s)) :=
      intervalIntegral.integral_congr fun s _ => by simp [hNp _]
    rw [hvol] at ht0
    exact sub_eq_zero.1 (by simpa [sub_sub] using ht0)
  have hS_zero : ∀ᶠ p in 𝓝 (lam₀, x₀), ∀ ha' : a ≤ 0, ∀ hb' : 0 ≤ b, S p ⟨0, ha', hb'⟩ = p.2 := by
    filter_upwards [hS_int] with p hp ha' hb'
    have h0 := hp ha' hb' ⟨0, ha', hb'⟩
    simpa using h0
  have hS_derivWithin : ∀ᶠ p in 𝓝 (lam₀, x₀), ∀ (hab' : a ≤ b) (t : Set.Icc a b),
      HasDerivWithinAt (fun s => S p (clampIcc a b hab' s)) (f (p.1, S p t)) (Set.Icc a b) t := by
    filter_upwards [hS_int, hS_mem] with p hp_int hp_mem hab' t
    let g : ℝ → E := fun r => p.2 + ∫ s in (0 : ℝ)..r, f (p.1, S p (clampIcc a b hab' s))
    have hg_cont : Continuous fun s : ℝ => f (p.1, S p (clampIcc a b hab' s)) :=
      hf.continuousOn.comp_continuous
        (continuous_const.prodMk ((S p).continuous.comp (continuous_clampIcc a b hab')))
        (fun s => hp_mem _)
    have hg_deriv : HasDerivAt g (f (p.1, S p (clampIcc a b hab' t))) t := by
      have hi := intervalIntegral.integral_hasDerivAt_right
        (hg_cont.intervalIntegrable 0 t)
        (hg_cont.stronglyMeasurableAtFilter _ _)
        hg_cont.continuousAt
      simpa [g] using hi.const_add p.2
    have hcl_t : clampIcc a b hab' t = t := Subtype.ext (clampIcc_of_mem hab' t.2)
    rw [hcl_t] at hg_deriv
    refine hg_deriv.hasDerivWithinAt.congr (fun s hs => ?_) ?_
    · have hs' : S p ⟨s, hs⟩ = g s := by
        simpa [g] using hp_int ha hb ⟨s, hs⟩
      calc S p (clampIcc a b hab' s)
          = S p ⟨s, hs⟩ := by congr 1; ext; exact clampIcc_of_mem hab' hs
        _ = g s := hs'
    · calc S p (clampIcc a b hab' t)
          = S p t := by rw [hcl_t]
        _ = g t := by simpa [g] using hp_int ha hb t
  exact ⟨⟨S, hS_cd, fun t => by rw [hS_self]; rfl, hS_mem, hS_zero, hS_int, hS_derivWithin⟩⟩

end CrossZero.Fiber
