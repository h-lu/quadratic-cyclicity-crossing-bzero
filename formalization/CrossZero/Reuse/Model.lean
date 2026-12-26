module

/- Port of Haibo Lu, CrossBHalf/Model.lean. Source and edits in REUSE.md. -/
public import CrossZero.Reuse.Defs
public import CrossZero.Reuse.Flow
public import CrossZero.Reuse.Poincare
public import CrossZero.Reuse.PoincareDisc
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

attribute [local instance 2000] CrossZero.QuadField.toEuclid._proof_2
noncomputable section

open Filter Metric Set Topology

namespace CrossZero

/-! ## Section 1: Reference fields and model parameters -/

/-- Unperturbed quadratic center `X_B : ẋ = -y + B x², ẏ = x (1 + y)`. -/
def X_B (B : ℝ) : QuadField where
  p00 := 0
  p10 := 0
  p01 := -1
  p20 := B
  p11 := 0
  p02 := 0
  q00 := 0
  q10 := 1
  q01 := 0
  q20 := 0
  q11 := 1
  q02 := 0

@[simp] lemma X_B_eval (B x y : ℝ) :
    (X_B B).eval (x, y) = (-y + B * x ^ 2, x * (1 + y)) := by
  ext <;> dsimp [X_B, QuadField.eval] <;> ring

lemma norm_X_B_sub (B₁ B₂ : ℝ) : ‖X_B B₁ - X_B B₂‖ = |B₁ - B₂| := by
  rw [QuadField.norm_eq_sqrt]
  change Real.sqrt ((0 - 0) ^ 2 + (0 - 0) ^ 2 + (-1 - (-1)) ^ 2 + (B₁ - B₂) ^ 2 +
    (0 - 0) ^ 2 + (0 - 0) ^ 2 + (0 - 0) ^ 2 + (1 - 1) ^ 2 + (0 - 0) ^ 2 +
    (0 - 0) ^ 2 + (1 - 1) ^ 2 + (0 - 0) ^ 2) = |B₁ - B₂|
  have h : (0 - 0 : ℝ) ^ 2 + (0 - 0) ^ 2 + (-1 - (-1)) ^ 2 + (B₁ - B₂) ^ 2 +
      (0 - 0) ^ 2 + (0 - 0) ^ 2 + (0 - 0) ^ 2 + (1 - 1) ^ 2 + (0 - 0) ^ 2 +
      (0 - 0) ^ 2 + (1 - 1) ^ 2 + (0 - 0) ^ 2 = (B₁ - B₂) ^ 2 := by ring
  rw [h]
  exact Real.sqrt_sq_eq_abs _

lemma continuous_X_B : Continuous X_B := by
  rw [Metric.continuous_iff]
  intro B ε hε
  refine ⟨ε, hε, fun B' hB' => ?_⟩
  rw [dist_eq_norm, norm_X_B_sub]
  simpa [Real.dist_eq] using hB'

/-- Regular normal-form chart `(1.3)` written in `(x, y)` with `q = 1 + y` and `B = (1 + p) / 2`. -/
def chartField (p k α b δ : ℝ) : QuadField where
  p00 := -k
  p10 := b + α
  p01 := -(1 + 2 * k)
  p20 := (1 + p) / 2
  p11 := α
  p02 := -k
  q00 := δ
  q10 := 1
  q01 := 0
  q20 := 0
  q11 := 1
  q02 := 0

@[simp] lemma chartField_eval (p k α b δ x y : ℝ) :
    (chartField p k α b δ).eval (x, y) =
      (1 - (1 + y) - k * (1 + y) ^ 2 + (b + α * (1 + y)) * x + ((1 + p) / 2) * x ^ 2,
       x * (1 + y) + δ) := by
  ext <;> dsimp [chartField, QuadField.eval] <;> ring

lemma X_B_eq_chartField (B : ℝ) : X_B B = chartField (2 * B - 1) 0 0 0 0 := by
  ext <;> simp [X_B, chartField]

/-! ## Section 4: Reversibility of `chartField p k 0 0 0` -/

/-- Reflection `(x, y) ↦ (-x, y)` across the vertical axis `x = 0`. -/
def reflectX : AffineEquiv ℝ (ℝ × ℝ) (ℝ × ℝ) where
  toFun z := (-z.1, z.2)
  invFun z := (-z.1, z.2)
  left_inv z := by ext <;> simp
  right_inv z := by ext <;> simp
  linear :=
    { toFun v := (-v.1, v.2)
      invFun v := (-v.1, v.2)
      left_inv v := by ext <;> simp
      right_inv v := by ext <;> simp
      map_add' u v := by ext <;> simp <;> ring
      map_smul' r u := by ext <;> simp <;> ring }
  map_vadd' p v := by ext <;> simp <;> ring

@[simp] lemma reflectX_apply (z : ℝ × ℝ) : reflectX z = (-z.1, z.2) := rfl
@[simp] lemma reflectX_symm (z : ℝ × ℝ) : reflectX.symm z = (-z.1, z.2) := rfl

lemma chartField_reversible (p k : ℝ) :
    (chartField p k 0 0 0).pushforward reflectX (-1) = chartField p k 0 0 0 := by
  apply QuadField.ext_of_eval_eq
  intro z
  rw [QuadField.pushforward_eval, reflectX_symm]
  dsimp [reflectX]
  rw [chartField_eval, chartField_eval]
  ext <;> dsimp <;> ring

/-- Every periodic orbit of the reversible field `chartField p k 0 0 0` crossing `x = 0` fails to
be isolated (and thus is never a limit cycle). -/
lemma not_isLimitCycle_of_reversible {p k y₀ : ℝ} {Γ : Set (ℝ × ℝ)}
    (hΓ : IsPeriodicOrbit (chartField p k 0 0 0) Γ) (hy₀ : ((0 : ℝ), y₀) ∈ Γ) :
    ¬ IsLimitCycle (chartField p k 0 0 0) Γ := by
  set X := chartField p k 0 0 0
  have hX_rev : X.pushforward reflectX (-1) = X := chartField_reversible p k
  have hne : X.eval (0, y₀) ≠ 0 := periodicOrbit_eval_ne_zero hΓ (0, y₀) hy₀
  have hv1 : (X.eval (0, y₀)).1 ≠ 0 := by
    intro h0
    apply hne
    ext
    · exact h0
    · simp [X, chartField_eval]
  have htrans : det2 (X.eval (0, y₀)) (0, 1) ≠ 0 := by
    simpa [det2_apply] using hv1
  obtain ⟨γ₀, T₀, hγ₀, hmin⟩ := exists_isMinimalPeriodParam hΓ (0, y₀) hy₀
  obtain ⟨P, τ, δ, hret⟩ := exists_isFirstReturnMap hγ₀ hmin htrans
  have hP_cd : ContDiffOn ℝ (⊤ : ℕ∞) P (Set.Ioo (-δ) δ) := hret.2.2.2.2.1
  have hP0 : P 0 = 0 := hret.2.2.2.2.2.2.1
  have hδ : 0 < δ := hret.2.2.2.1
  have hP_cont : ContinuousAt P 0 :=
    hP_cd.continuousOn.continuousAt (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.2 hδ, hδ⟩)
  have hderiv_pos : 0 < deriv P 0 := by
    rw [← floquetMultiplier_eq_deriv hret]
    exact floquetMultiplier_pos hΓ
  have hP'_cont : ContinuousAt (deriv P) 0 := by
    have hP_cd2 : ContDiffOn ℝ 2 P (Set.Ioo (-δ) δ) := hP_cd.of_le (by simp)
    have hd : ContDiffOn ℝ 1 (deriv P) (Set.Ioo (-δ) δ) :=
      (hP_cd2.derivWithin isOpen_Ioo.uniqueDiffOn (by norm_num)).congr
        fun s hs => (derivWithin_of_isOpen isOpen_Ioo hs).symm
    exact hd.continuousOn.continuousAt (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.2 hδ, hδ⟩)
  obtain ⟨δ₁, hδ₁_pos, hδ₁_le, hderiv_pos_on⟩ :
      ∃ δ₁ > 0, δ₁ ≤ δ ∧ ∀ s ∈ Set.Ioo (-δ₁) δ₁, 0 < deriv P s := by
    obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.1 hP'_cont (deriv P 0) hderiv_pos
    refine ⟨min δ r, lt_min hδ hr_pos, min_le_left _ _, fun s hs => ?_⟩
    have hrs := hr (by
      rw [Real.dist_eq, sub_zero, abs_lt]
      exact ⟨by linarith [hs.1, min_le_right δ r], hs.2.trans_le (min_le_right δ r)⟩)
    rw [Real.dist_eq] at hrs
    linarith [(abs_lt.1 hrs).1]
  have hev_small : ∀ᶠ s in 𝓝 (0 : ℝ),
      s ∈ Set.Ioo (-δ₁) δ₁ ∧ P s ∈ Set.Ioo (-δ₁) δ₁ ∧ P (P s) ∈ Set.Ioo (-δ) δ := by
    have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), s ∈ Set.Ioo (-δ₁) δ₁ :=
      isOpen_Ioo.mem_nhds ⟨neg_lt_zero.2 hδ₁_pos, hδ₁_pos⟩
    have h2 : ∀ᶠ s in 𝓝 (0 : ℝ), P s ∈ Set.Ioo (-δ₁) δ₁ :=
      hP_cont.preimage_mem_nhds (by rw [hP0]; exact isOpen_Ioo.mem_nhds ⟨neg_lt_zero.2 hδ₁_pos, hδ₁_pos⟩)
    have hP_cont0 : ContinuousAt P (P 0) := by rw [hP0]; exact hP_cont
    have hPP_cont : ContinuousAt (fun s => P (P s)) 0 := hP_cont0.comp hP_cont
    have h3 : ∀ᶠ s in 𝓝 (0 : ℝ), P (P s) ∈ Set.Ioo (-δ) δ :=
      hPP_cont.preimage_mem_nhds
        (by rw [hP0, hP0]; exact isOpen_Ioo.mem_nhds ⟨neg_lt_zero.2 hδ, hδ⟩)
    exact h1.and (h2.and h3)
  have hinv : ∀ᶠ s in 𝓝 (0 : ℝ), P (P s) = s := by
    filter_upwards [hev_small] with s ⟨hs1, hPs1, hPPs⟩
    have hs_δ : s ∈ Set.Ioo (-δ) δ := ⟨(neg_le_neg hδ₁_le).trans_lt hs1.1, hs1.2.trans_le hδ₁_le⟩
    have hPs_δ : P s ∈ Set.Ioo (-δ) δ :=
      ⟨(neg_le_neg hδ₁_le).trans_lt hPs1.1, hPs1.2.trans_le hδ₁_le⟩
    obtain ⟨γs, hode_s, h0_s, hret_s, hpos_s, hno_s⟩ := hret.2.2.2.2.2.2.2.2 s hs_δ
    obtain ⟨γPs, hode_Ps, h0_Ps, hret_Ps, hpos_Ps, hno_Ps⟩ := hret.2.2.2.2.2.2.2.2 (P s) hPs_δ
    let γrev : ℝ → ℝ × ℝ := fun t => reflectX (γs (τ s - t))
    have hode_rev : ∀ t ∈ Set.Icc 0 (τ s), HasDerivAt γrev (X.eval (γrev t)) t := by
      intro t ht
      have ht' : τ s - t ∈ Set.Icc 0 (τ s) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have hderiv_arg : HasDerivAt (fun u : ℝ => τ s - u) (-1) t := by
        simpa using (hasDerivAt_const t (τ s)).fun_sub (hasDerivAt_id' t)
      have hcomp := (hode_s (τ s - t) ht').scomp t hderiv_arg
      have hA := (QuadField.hasFDerivAt_affineEquiv reflectX (γs (τ s - t))).comp_hasDerivAt t hcomp
      refine hA.congr_deriv ?_
      conv_rhs => rw [← hX_rev]
      rw [QuadField.pushforward_eval, reflectX.symm_apply_apply, ← map_smul]
      rfl
    have h0_rev : γrev 0 = (0, y₀) + P s • (0, 1) := by
      dsimp [γrev]
      rw [sub_zero, hret_s]
      ext <;> simp
    have hret_rev : γrev (τ s) = (0, y₀) + s • (0, 1) := by
      dsimp [γrev]
      rw [sub_self, h0_s]
      ext <;> simp
    have hno_rev : ∀ t ∈ Set.Ioo 0 (τ s),
        γrev t ∉ (fun u => (0, y₀) + u • ((0 : ℝ), (1 : ℝ))) '' Set.Ioo (-δ) δ := by
      rintro t ht ⟨u, hu, heq⟩
      apply hno_s (τ s - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      refine ⟨u, hu, ?_⟩
      have hthis := congrArg reflectX.symm heq
      dsimp only [γrev] at hthis
      rw [reflectX.symm_apply_apply] at hthis
      rw [← hthis]
      ext <;> simp [reflectX_symm]
    have hτ_eq : τ (P s) = τ s := by
      rcases lt_trichotomy (τ (P s)) (τ s) with hlt | heq | hgt
      · have huniq : γPs (τ (P s)) = γrev (τ (P s)) := quadField_ode_unique (X := X) isPreconnected_Icc
          (left_mem_Icc.2 hpos_Ps.le)
          (fun t ht => (hode_Ps t ht).hasDerivWithinAt)
          (fun t ht => (hode_rev t ⟨ht.1, ht.2.trans hlt.le⟩).hasDerivWithinAt)
          (by rw [h0_Ps, h0_rev]) (τ (P s)) (right_mem_Icc.2 hpos_Ps.le)
        exfalso
        refine hno_rev (τ (P s)) ⟨hpos_Ps, hlt⟩ ⟨P (P s), hPPs, ?_⟩
        rw [← huniq, hret_Ps]
      · exact heq
      · have huniq : γPs (τ s) = γrev (τ s) := quadField_ode_unique (X := X) isPreconnected_Icc
          (left_mem_Icc.2 hpos_s.le)
          (fun t ht => (hode_Ps t ⟨ht.1, ht.2.trans hgt.le⟩).hasDerivWithinAt)
          (fun t ht => (hode_rev t ht).hasDerivWithinAt)
          (by rw [h0_Ps, h0_rev]) (τ s) (right_mem_Icc.2 hpos_s.le)
        exfalso
        refine hno_Ps (τ s) ⟨hpos_s, hgt⟩ ⟨s, hs_δ, ?_⟩
        rw [huniq, hret_rev]
    have huniq : γPs (τ s) = γrev (τ s) := quadField_ode_unique (X := X) isPreconnected_Icc
      (left_mem_Icc.2 hpos_s.le)
      (fun t ht => (hode_Ps t (hτ_eq ▸ ht)).hasDerivWithinAt)
      (fun t ht => (hode_rev t ht).hasDerivWithinAt)
      (by rw [h0_Ps, h0_rev]) (τ s) (right_mem_Icc.2 hpos_s.le)
    have hpt : (0, y₀) + P (P s) • ((0 : ℝ), (1 : ℝ)) = (0, y₀) + s • ((0 : ℝ), (1 : ℝ)) := by
      rw [← hret_rev, ← huniq, ← hτ_eq, hret_Ps]
    simpa using congrArg Prod.snd hpt
  have hP_mono : StrictMonoOn P (Set.Ioo (-δ₁) δ₁) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo (-δ₁) δ₁) ?_ fun s hs => ?_
    · exact (hP_cd.mono (Set.Ioo_subset_Ioo (neg_le_neg hδ₁_le) hδ₁_le)).continuousOn
    · exact hderiv_pos_on s (by simpa [interior_Ioo] using hs)
  have hid : P =ᶠ[𝓝 0] id := by
    filter_upwards [hev_small, hinv] with s ⟨hs1, hPs1, _⟩ hPPs
    change P s = s
    rcases lt_trichotomy (P s) s with hlt | heq | hgt
    · exact absurd (hP_mono hPs1 hs1 hlt) (by rw [hPPs]; exact lt_asymm hlt)
    · exact heq
    · exact absurd (hP_mono hs1 hPs1 hgt) (by rw [hPPs]; exact lt_asymm hgt)
  exact not_isLimitCycle_of_eventually_eq_id hret hid

/-! ## Section 5: Full 12-coefficient chart normalization (Section 2.1) -/

lemma abs_coeffs_le_norm (Z : QuadField) :
    |Z.p00| ≤ ‖Z‖ ∧ |Z.p10| ≤ ‖Z‖ ∧ |Z.p01| ≤ ‖Z‖ ∧
    |Z.p20| ≤ ‖Z‖ ∧ |Z.p11| ≤ ‖Z‖ ∧ |Z.p02| ≤ ‖Z‖ ∧
    |Z.q00| ≤ ‖Z‖ ∧ |Z.q10| ≤ ‖Z‖ ∧ |Z.q01| ≤ ‖Z‖ ∧
    |Z.q20| ≤ ‖Z‖ ∧ |Z.q11| ≤ ‖Z‖ ∧ |Z.q02| ≤ ‖Z‖ := by
  have hsq := Z.norm_sq_eq
  have one : ∀ x : ℝ, x ^ 2 ≤ ‖Z‖ ^ 2 → |x| ≤ ‖Z‖ := fun x hx => by
    rw [← sq_abs x] at hx
    nlinarith [abs_nonneg x, norm_nonneg Z]
  refine ⟨one _ ?_, one _ ?_, one _ ?_, one _ ?_, one _ ?_, one _ ?_,
          one _ ?_, one _ ?_, one _ ?_, one _ ?_, one _ ?_, one _ ?_⟩ <;>
    nlinarith [sq_nonneg Z.p00, sq_nonneg Z.p10, sq_nonneg Z.p01, sq_nonneg Z.p20,
      sq_nonneg Z.p11, sq_nonneg Z.p02, sq_nonneg Z.q00, sq_nonneg Z.q10,
      sq_nonneg Z.q01, sq_nonneg Z.q20, sq_nonneg Z.q11, sq_nonneg Z.q02]

private lemma abs_sub_X_B_le_norm (B₀ : ℝ) (Y : QuadField) :
    |Y.p00| ≤ ‖Y - X_B B₀‖ ∧ |Y.p10| ≤ ‖Y - X_B B₀‖ ∧ |Y.p01 + 1| ≤ ‖Y - X_B B₀‖ ∧
    |Y.p20 - B₀| ≤ ‖Y - X_B B₀‖ ∧ |Y.p11| ≤ ‖Y - X_B B₀‖ ∧ |Y.p02| ≤ ‖Y - X_B B₀‖ ∧
    |Y.q00| ≤ ‖Y - X_B B₀‖ ∧ |Y.q10 - 1| ≤ ‖Y - X_B B₀‖ ∧ |Y.q01| ≤ ‖Y - X_B B₀‖ ∧
    |Y.q20| ≤ ‖Y - X_B B₀‖ ∧ |Y.q11 - 1| ≤ ‖Y - X_B B₀‖ ∧ |Y.q02| ≤ ‖Y - X_B B₀‖ := by
  have hc := abs_coeffs_le_norm (Y - X_B B₀)
  change |Y.p00 - 0| ≤ ‖Y - X_B B₀‖ ∧ |Y.p10 - 0| ≤ ‖Y - X_B B₀‖ ∧
    |Y.p01 - (-1)| ≤ ‖Y - X_B B₀‖ ∧ |Y.p20 - B₀| ≤ ‖Y - X_B B₀‖ ∧
    |Y.p11 - 0| ≤ ‖Y - X_B B₀‖ ∧ |Y.p02 - 0| ≤ ‖Y - X_B B₀‖ ∧
    |Y.q00 - 0| ≤ ‖Y - X_B B₀‖ ∧ |Y.q10 - 1| ≤ ‖Y - X_B B₀‖ ∧
    |Y.q01 - 0| ≤ ‖Y - X_B B₀‖ ∧ |Y.q20 - 0| ≤ ‖Y - X_B B₀‖ ∧
    |Y.q11 - 1| ≤ ‖Y - X_B B₀‖ ∧ |Y.q02 - 0| ≤ ‖Y - X_B B₀‖ at hc
  simpa only [sub_zero, sub_neg_eq_add] using hc

/-- Shear `(x, y) ↦ (x, y + v x)` used in step 1 of Section 2.1. -/
def shearY (v : ℝ) : AffineEquiv ℝ (ℝ × ℝ) (ℝ × ℝ) where
  toFun z := (z.1, z.2 + v * z.1)
  invFun z := (z.1, z.2 - v * z.1)
  left_inv z := by ext <;> dsimp <;> ring
  right_inv z := by ext <;> dsimp <;> ring
  linear :=
    { toFun a := (a.1, a.2 + v * a.1)
      invFun a := (a.1, a.2 - v * a.1)
      left_inv a := by ext <;> dsimp <;> ring
      right_inv a := by ext <;> dsimp <;> ring
      map_add' a b := by ext <;> simp <;> ring
      map_smul' r a := by ext <;> simp <;> ring }
  map_vadd' p a := by ext <;> simp <;> ring

@[simp] lemma shearY_apply (v : ℝ) (z : ℝ × ℝ) : shearY v z = (z.1, z.2 + v * z.1) := rfl
@[simp] lemma shearY_symm (v : ℝ) (z : ℝ × ℝ) : (shearY v).symm z = (z.1, z.2 - v * z.1) := rfl

/-- Second affine step `q = y₁ + n/j`, `X = j x + d₁ + d₂ q` (`j ≠ 0`). -/
def midAffine (n j d₁ d₂ : ℝ) (hj : j ≠ 0) : AffineEquiv ℝ (ℝ × ℝ) (ℝ × ℝ) where
  toFun z := (j * z.1 + d₁ + d₂ * (z.2 + n / j), z.2 + n / j)
  invFun w := ((w.1 - d₁ - d₂ * w.2) / j, w.2 - n / j)
  left_inv z := by
    ext <;> dsimp <;> field_simp [hj] <;> ring
  right_inv w := by
    ext <;> dsimp <;> field_simp [hj] <;> ring
  linear :=
    { toFun v := (j * v.1 + d₂ * v.2, v.2)
      invFun u := ((u.1 - d₂ * u.2) / j, u.2)
      left_inv v := by ext <;> dsimp <;> field_simp [hj] <;> ring
      right_inv u := by ext <;> dsimp <;> field_simp [hj] <;> ring
      map_add' u v := by ext <;> simp <;> ring
      map_smul' r u := by ext <;> simp <;> ring }
  map_vadd' p v := by ext <;> simp <;> ring

/-- Final rescaling step `(X, q) ↦ (X / √c₀, c₁ q / c₀ - 1)` (`c₀ > 0, c₁ ≠ 0`). -/
def scaleShiftAffine (c₀ c₁ : ℝ) (hc0 : 0 < c₀) (hc1 : c₁ ≠ 0) :
    AffineEquiv ℝ (ℝ × ℝ) (ℝ × ℝ) where
  toFun z := (z.1 / Real.sqrt c₀, c₁ * z.2 / c₀ - 1)
  invFun w := (Real.sqrt c₀ * w.1, c₀ * (w.2 + 1) / c₁)
  left_inv z := by
    have hrt : Real.sqrt c₀ ≠ 0 := (Real.sqrt_pos.2 hc0).ne'
    ext <;> dsimp <;> field_simp [hc0.ne', hc1, hrt] <;> ring
  right_inv w := by
    have hrt : Real.sqrt c₀ ≠ 0 := (Real.sqrt_pos.2 hc0).ne'
    ext <;> dsimp <;> field_simp [hc0.ne', hc1, hrt] <;> ring
  linear :=
    { toFun v := (v.1 / Real.sqrt c₀, c₁ * v.2 / c₀)
      invFun u := (Real.sqrt c₀ * u.1, c₀ * u.2 / c₁)
      left_inv v := by
        have hrt : Real.sqrt c₀ ≠ 0 := (Real.sqrt_pos.2 hc0).ne'
        ext <;> dsimp <;> field_simp [hc0.ne', hc1, hrt]
      right_inv u := by
        have hrt : Real.sqrt c₀ ≠ 0 := (Real.sqrt_pos.2 hc0).ne'
        ext <;> dsimp <;> field_simp [hc0.ne', hc1, hrt]
      map_add' u v := by ext <;> simp <;> ring
      map_smul' r u := by ext <;> simp <;> ring }
  map_vadd' p v := by ext <;> simp <;> ring

private lemma scaleShiftAffine_pushforward_chart {Y : QuadField} {c₀ c₁ d₀ : ℝ}
    (hc0 : 0 < c₀) (hc1 : c₁ ≠ 0)
    (hY : ∀ X q : ℝ, Y.eval (X, q) =
      (c₀ - c₁ * q - (-Y.p02) * q ^ 2 + (Y.p10 + Y.p11 * q) * X + Y.p20 * X ^ 2, X * q + d₀)) :
    Y.pushforward (scaleShiftAffine c₀ c₁ hc0 hc1) (Real.sqrt c₀)⁻¹ =
      chartField (2 * Y.p20 - 1) (c₀ * (-Y.p02) / c₁ ^ 2)
        (Y.p11 * Real.sqrt c₀ / c₁) (Y.p10 / Real.sqrt c₀)
        (c₁ * d₀ / (c₀ * Real.sqrt c₀)) := by
  apply QuadField.ext_of_eval_eq
  intro z
  rw [QuadField.pushforward_eval]
  have hrt : Real.sqrt c₀ ≠ 0 := (Real.sqrt_pos.2 hc0).ne'
  have hsq : Real.sqrt c₀ ^ 2 = c₀ := Real.sq_sqrt hc0.le
  have hsymm : (scaleShiftAffine c₀ c₁ hc0 hc1).symm z =
      (Real.sqrt c₀ * z.1, c₀ * (z.2 + 1) / c₁) := rfl
  rw [hsymm, hY, chartField_eval]
  dsimp [scaleShiftAffine]
  ext
  · dsimp only
    generalize Real.sqrt c₀ = r at hrt hsq ⊢
    rw [← hsq]
    field_simp [hc1, hrt]
    ring
  · dsimp only
    field_simp [hc0.ne', hc1, hrt]
    ring

private lemma norm_vec2_le_abs {x y : ℝ} : ‖(x, y)‖ ≤ |x| + |y| := by
  rw [Prod.norm_def]
  exact max_le (by linarith [abs_nonneg y, Real.norm_eq_abs x])
    (by linarith [abs_nonneg x, Real.norm_eq_abs y])

private lemma shearY_eval (Y : QuadField) (v x y : ℝ) :
    (Y.pushforward (shearY v) 1).eval (x, y) =
      ((Y.eval (x, y - v * x)).1, (Y.eval (x, y - v * x)).2 + v * (Y.eval (x, y - v * x)).1) := by
  rw [QuadField.pushforward_eval, shearY_symm, one_smul]
  ext <;> dsimp [shearY] <;> ring

private lemma quadField_eval_coeffs_all (Z : QuadField) :
    (Z.p00 = (Z.eval (0, 0)).1 ∧
     Z.p10 = ((Z.eval (1, 0)).1 - (Z.eval (-1, 0)).1) / 2 ∧
     Z.p01 = ((Z.eval (0, 1)).1 - (Z.eval (0, -1)).1) / 2 ∧
     Z.p20 = ((Z.eval (1, 0)).1 + (Z.eval (-1, 0)).1) / 2 - (Z.eval (0, 0)).1 ∧
     Z.p02 = ((Z.eval (0, 1)).1 + (Z.eval (0, -1)).1) / 2 - (Z.eval (0, 0)).1 ∧
     Z.p11 = (Z.eval (1, 1)).1 - (Z.eval (1, 0)).1 - (Z.eval (0, 1)).1 + (Z.eval (0, 0)).1) ∧
    (Z.q00 = (Z.eval (0, 0)).2 ∧
     Z.q10 = ((Z.eval (1, 0)).2 - (Z.eval (-1, 0)).2) / 2 ∧
     Z.q01 = ((Z.eval (0, 1)).2 - (Z.eval (0, -1)).2) / 2 ∧
     Z.q20 = ((Z.eval (1, 0)).2 + (Z.eval (-1, 0)).2) / 2 - (Z.eval (0, 0)).2 ∧
     Z.q02 = ((Z.eval (0, 1)).2 + (Z.eval (0, -1)).2) / 2 - (Z.eval (0, 0)).2 ∧
     Z.q11 = (Z.eval (1, 1)).2 - (Z.eval (1, 0)).2 - (Z.eval (0, 1)).2 + (Z.eval (0, 0)).2) := by
  dsimp [QuadField.eval]
  refine ⟨⟨by ring, by ring, by ring, by ring, by ring, by ring⟩,
          ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩⟩

/-- Cubic shear polynomial eliminating the `x²` term in the second component. -/
def cubicShearPoly (Y : QuadField) (v : ℝ) : ℝ :=
  Y.q20 + (Y.p20 - Y.q11) * v + (Y.q02 - Y.p11) * v ^ 2 + Y.p02 * v ^ 3

lemma pushforward_shearY_q20 (Y : QuadField) (v : ℝ) :
    (Y.pushforward (shearY v) 1).q20 = cubicShearPoly Y v := by
  rw [(quadField_eval_coeffs_all (Y.pushforward (shearY v) 1)).2.2.2.2.1]
  simp only [shearY_eval]
  dsimp [QuadField.eval, cubicShearPoly]
  ring

lemma pushforward_shearY_p20 (Y : QuadField) (v : ℝ) :
    (Y.pushforward (shearY v) 1).p20 = Y.p20 - Y.p11 * v + Y.p02 * v ^ 2 := by
  rw [(quadField_eval_coeffs_all (Y.pushforward (shearY v) 1)).1.2.2.2.1]
  simp only [shearY_eval]
  dsimp [QuadField.eval]
  ring

lemma pushforward_shearY_q11 (Y : QuadField) (v : ℝ) :
    (Y.pushforward (shearY v) 1).q11 = Y.q11 - 2 * Y.q02 * v + v * (Y.p11 - 2 * Y.p02 * v) := by
  rw [(quadField_eval_coeffs_all (Y.pushforward (shearY v) 1)).2.2.2.2.2.2]
  simp only [shearY_eval]
  dsimp [QuadField.eval]
  ring

private lemma pushforward_shearY_p00 (Y : QuadField) (v : ℝ) :
    (Y.pushforward (shearY v) 1).p00 = Y.p00 := by
  rw [(quadField_eval_coeffs_all _).1.1]; simp only [shearY_eval]; dsimp [QuadField.eval]; ring

private lemma pushforward_shearY_p10 (Y : QuadField) (v : ℝ) :
    (Y.pushforward (shearY v) 1).p10 = Y.p10 - v * Y.p01 := by
  rw [(quadField_eval_coeffs_all _).1.2.1]; simp only [shearY_eval]; dsimp [QuadField.eval]; ring

private lemma pushforward_shearY_p01 (Y : QuadField) (v : ℝ) :
    (Y.pushforward (shearY v) 1).p01 = Y.p01 := by
  rw [(quadField_eval_coeffs_all _).1.2.2.1]; simp only [shearY_eval]; dsimp [QuadField.eval]; ring

private lemma pushforward_shearY_p11 (Y : QuadField) (v : ℝ) :
    (Y.pushforward (shearY v) 1).p11 = Y.p11 - 2 * Y.p02 * v := by
  rw [(quadField_eval_coeffs_all _).1.2.2.2.2.2]; simp only [shearY_eval]; dsimp [QuadField.eval]; ring

private lemma pushforward_shearY_p02 (Y : QuadField) (v : ℝ) :
    (Y.pushforward (shearY v) 1).p02 = Y.p02 := by
  rw [(quadField_eval_coeffs_all _).1.2.2.2.2.1]; simp only [shearY_eval]; dsimp [QuadField.eval]; ring

private lemma pushforward_shearY_q00 (Y : QuadField) (v : ℝ) :
    (Y.pushforward (shearY v) 1).q00 = Y.q00 + v * Y.p00 := by
  rw [(quadField_eval_coeffs_all _).2.1]; simp only [shearY_eval]; dsimp [QuadField.eval]; ring

private lemma pushforward_shearY_q10 (Y : QuadField) (v : ℝ) :
    (Y.pushforward (shearY v) 1).q10 = Y.q10 - v * Y.q01 + v * Y.p10 - v ^ 2 * Y.p01 := by
  rw [(quadField_eval_coeffs_all _).2.2.1]; simp only [shearY_eval]; dsimp [QuadField.eval]; ring

private lemma pushforward_shearY_q01 (Y : QuadField) (v : ℝ) :
    (Y.pushforward (shearY v) 1).q01 = Y.q01 + v * Y.p01 := by
  rw [(quadField_eval_coeffs_all _).2.2.2.1]; simp only [shearY_eval]; dsimp [QuadField.eval]; ring

private lemma pushforward_shearY_q02 (Y : QuadField) (v : ℝ) :
    (Y.pushforward (shearY v) 1).q02 = Y.q02 + v * Y.p02 := by
  rw [(quadField_eval_coeffs_all _).2.2.2.2.2.1]; simp only [shearY_eval]; dsimp [QuadField.eval]; ring

lemma exists_shear_root {B₀ : ℝ} (hB₀ : B₀ < 1) {Y : QuadField}
    (hY : ‖Y - X_B B₀‖ ≤ min ((1 - B₀) / 16) (1 / 64)) :
    ∃ v : ℝ, |v| ≤ (4 / (1 - B₀)) * ‖Y - X_B B₀‖ ∧ cubicShearPoly Y v = 0 := by
  set d := ‖Y - X_B B₀‖
  have hd_nn : 0 ≤ d := norm_nonneg _
  have hB1 : 0 < 1 - B₀ := by linarith
  have hc := abs_sub_X_B_le_norm B₀ Y
  rcases hc with ⟨_, _, _, hp20, hp11, hp02, _, _, _, hq20, hq11, hq02⟩
  set R := (4 / (1 - B₀)) * d
  have hR_nn : 0 ≤ R := by positivity
  have hR_le : R ≤ 1 / 4 := by
    have h1 : d ≤ (1 - B₀) / 16 := hY.trans (min_le_left _ _)
    dsimp [R]
    rw [div_mul_eq_mul_div, div_le_iff₀ hB1]
    linarith
  have hd_small : d ≤ (1 - B₀) / 16 := hY.trans (min_le_left _ _)
  have hderiv : ∀ v ∈ Set.Icc (-R) R,
      HasDerivAt (cubicShearPoly Y)
        ((Y.p20 - Y.q11) + 2 * (Y.q02 - Y.p11) * v + 3 * Y.p02 * v ^ 2) v ∧
      (Y.p20 - Y.q11) + 2 * (Y.q02 - Y.p11) * v + 3 * Y.p02 * v ^ 2 ≤ -(1 - B₀) / 2 := by
    intro v hv
    refine ⟨?_, ?_⟩
    · have h0 := hasDerivAt_const v Y.q20
      have h1 := ((hasDerivAt_id' v).const_mul (Y.p20 - Y.q11))
      have h2 := (((hasDerivAt_id' v).fun_pow 2).const_mul (Y.q02 - Y.p11))
      have h3 := (((hasDerivAt_id' v).fun_pow 3).const_mul Y.p02)
      refine (((h0.fun_add h1).fun_add h2).fun_add h3).congr_deriv ?_
      simp only [Nat.reduceSub, pow_one, mul_one, zero_add]
      ring
    · have hv_abs : |v| ≤ 1 / 4 := abs_le.2 ⟨by linarith [hv.1], hv.2.trans hR_le⟩
      have hv2_abs : v ^ 2 ≤ 1 / 16 := by
        rw [← sq_abs v]
        nlinarith [abs_nonneg v]
      have hp20_le : Y.p20 - B₀ ≤ d := (abs_le.1 hp20).2
      have hq11_ge : -d ≤ Y.q11 - 1 := (abs_le.1 hq11).1
      have hdiff1 : Y.p20 - Y.q11 ≤ B₀ - 1 + 2 * d := by linarith
      have hq02p11 : |2 * (Y.q02 - Y.p11) * v| ≤ d := by
        have hq02' : |Y.q02| ≤ d := hq02
        have hp11' : |Y.p11| ≤ d := hp11
        have h1 : |Y.q02 - Y.p11| ≤ 2 * d := (abs_sub _ _).trans (by linarith)
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have h2 : 2 * |Y.q02 - Y.p11| ≤ 4 * d := by linarith
        calc 2 * |Y.q02 - Y.p11| * |v| ≤ (4 * d) * (1 / 4) := by
              exact mul_le_mul h2 hv_abs (abs_nonneg _) (by positivity)
          _ = d := by ring
      have hp02_v2 : |3 * Y.p02 * v ^ 2| ≤ d := by
        have hp02' : 3 * |Y.p02| ≤ 3 * d := by linarith
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_nonneg (sq_nonneg v)]
        calc 3 * |Y.p02| * v ^ 2 ≤ (3 * d) * (1 / 16) :=
              mul_le_mul hp02' hv2_abs (sq_nonneg v) (by positivity)
          _ ≤ d := by linarith
      have h2_le := (abs_le.1 hq02p11).2
      have h3_le := (abs_le.1 hp02_v2).2
      linarith
  have hmvt : ∀ x ∈ Set.Icc (-R) R, ∀ y ∈ Set.Icc (-R) R, x ≤ y →
      cubicShearPoly Y y - cubicShearPoly Y x ≤ (-(1 - B₀) / 2) * (y - x) := by
    intro x hx y hy hxy
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · simp
    · obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope (cubicShearPoly Y) _ hlt
        (fun z hz => (hderiv z ⟨hx.1.trans hz.1, hz.2.trans hy.2⟩).1.continuousAt.continuousWithinAt)
        (fun z hz => (hderiv z ⟨hx.1.trans hz.1.le, hz.2.le.trans hy.2⟩).1)
      have hc_le := (hderiv c ⟨hx.1.trans hc.1.le, hc.2.le.trans hy.2⟩).2
      rw [hce, div_le_iff₀ (sub_pos.2 hlt)] at hc_le
      linarith
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-R) R := ⟨by linarith, hR_nn⟩
  have hnegR : 0 ≤ cubicShearPoly Y (-R) := by
    have hm := hmvt (-R) ⟨le_rfl, by linarith⟩ 0 h0_mem (by linarith)
    have hq20_le : -d ≤ Y.q20 := (abs_le.1 hq20).1
    have h0_eq : cubicShearPoly Y 0 = Y.q20 := by simp [cubicShearPoly]
    dsimp [R] at hm ⊢
    rw [h0_eq] at hm
    have hmul : (-(1 - B₀) / 2) * (0 - -(4 / (1 - B₀) * d)) = -2 * d := by
      field_simp [hB1.ne']; ring
    linarith
  have hposR : cubicShearPoly Y R ≤ 0 := by
    have hm := hmvt 0 h0_mem R ⟨by linarith, le_rfl⟩ hR_nn
    have hq20_le : Y.q20 ≤ d := (abs_le.1 hq20).2
    have h0_eq : cubicShearPoly Y 0 = Y.q20 := by simp [cubicShearPoly]
    dsimp [R] at hm ⊢
    rw [h0_eq] at hm
    have hmul : (-(1 - B₀) / 2) * (4 / (1 - B₀) * d - 0) = -2 * d := by
      field_simp [hB1.ne']; ring
    linarith
  have hcont : ContinuousOn (cubicShearPoly Y) (Set.Icc (-R) R) := by
    intro z hz; exact (hderiv z hz).1.continuousAt.continuousWithinAt
  obtain ⟨v, hv, hv_eq⟩ := intermediate_value_Icc' (by linarith : -R ≤ R) hcont ⟨hposR, hnegR⟩
  exact ⟨v, abs_le.2 hv, hv_eq⟩

/-- `q`-coordinate identity after `midAffine`: `(Y₂.eval (X, q)).2 = X * q + d₀`. -/
lemma midAffine_pushforward_q {Y : QuadField} (hq20 : Y.q20 = 0) (hj : Y.q11 ≠ 0) :
    let n := Y.q10
    let j := Y.q11
    let d₀ := Y.q00 - Y.q01 * (n / j) + Y.q02 * (n / j) ^ 2
    let d₁ := Y.q01 - 2 * Y.q02 * (n / j)
    let d₂ := Y.q02
    let Y₂ := Y.pushforward (midAffine n j d₁ d₂ hj) 1
    ∀ X q : ℝ, (Y₂.eval (X, q)).2 = X * q + d₀ := by
  intro n j d₀ d₁ d₂ Y₂ X q
  rw [QuadField.pushforward_eval]
  have hsymm : (midAffine n j d₁ d₂ hj).symm (X, q) = ((X - d₁ - d₂ * q) / j, q - n / j) := rfl
  rw [hsymm, one_smul]
  dsimp [midAffine, QuadField.eval, d₀, d₁, d₂, n, j]
  rw [hq20]
  field_simp [hj]
  ring

private lemma quadField_eval_coeffs (Z : QuadField) :
    Z.p00 = (Z.eval (0, 0)).1 ∧
    Z.p10 = ((Z.eval (1, 0)).1 - (Z.eval (-1, 0)).1) / 2 ∧
    Z.p01 = ((Z.eval (0, 1)).1 - (Z.eval (0, -1)).1) / 2 ∧
    Z.p20 = ((Z.eval (1, 0)).1 + (Z.eval (-1, 0)).1) / 2 - (Z.eval (0, 0)).1 ∧
    Z.p02 = ((Z.eval (0, 1)).1 + (Z.eval (0, -1)).1) / 2 - (Z.eval (0, 0)).1 ∧
    Z.p11 = (Z.eval (1, 1)).1 - (Z.eval (1, 0)).1 - (Z.eval (0, 1)).1 + (Z.eval (0, 0)).1 :=
  (quadField_eval_coeffs_all Z).1

private lemma shearY_coeff_bounds {B₀ Kv : ℝ} (hB1 : 0 < 1 - B₀)
    (hKv : Kv = 4 / (1 - B₀)) {Y : QuadField} {v d : ℝ}
    (hd_def : d = ‖Y - X_B B₀‖) (hd_le : d ≤ 1 / 64)
    (hv_abs : |v| ≤ Kv * d) (hv_le1 : |v| ≤ 1) :
    let Y₁ := Y.pushforward (shearY v) 1
    let M₁ : ℝ := 6 + 6 * Kv
    |Y₁.p00| ≤ M₁ * d ∧
    |Y₁.p10| ≤ M₁ * d ∧
    |Y₁.p01 + 1| ≤ M₁ * d ∧
    |Y₁.p20 - B₀| ≤ M₁ * d ∧
    |Y₁.p20 - Y.p20| ≤ 2 * Kv * d ^ 2 ∧
    |Y₁.p11| ≤ M₁ * d ∧
    |Y₁.p02| ≤ M₁ * d ∧
    |Y₁.q00| ≤ M₁ * d ∧
    |Y₁.q10 - 1| ≤ M₁ * d ∧
    |Y₁.q01| ≤ M₁ * d ∧
    |Y₁.q11 - 1| ≤ M₁ * d ∧
    |Y₁.q11 - Y.q11| ≤ 5 * Kv * d ^ 2 ∧
    |Y₁.q02| ≤ M₁ * d := by
  intro Y₁ M₁
  have hd_nn : 0 ≤ d := hd_def ▸ norm_nonneg _
  have hc := abs_sub_X_B_le_norm B₀ Y
  rw [← hd_def] at hc
  rcases hc with ⟨hp00, hp10, hp01, hp20, hp11, hp02, hq00, hq10, hq01, hq20, hq11, hq02⟩
  have hKv_pos : 0 < Kv := by rw [hKv]; positivity
  have hp01_ub : |Y.p01| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub Y.p01 (-1)
    rw [abs_neg, abs_one, sub_neg_eq_add] at this
    linarith only [this, hp01, hd_le]
  have hv2_le : v ^ 2 ≤ Kv * d := by
    rw [← sq_abs v, sq]
    exact (mul_le_mul_of_nonneg_right hv_le1 (abs_nonneg v)).trans (by linarith only [hv_abs])
  have h4M1 : 4 * d ≤ M₁ * d := by dsimp [M₁]; nlinarith only [hKv_pos, hd_nn]
  have h4M2 : 3 * d + 2 * (Kv * d) ≤ M₁ * d := by dsimp [M₁]; nlinarith only [hKv_pos, hd_nn]
  have h4M3 : d + 5 * (Kv * d) ≤ M₁ * d := by dsimp [M₁]; nlinarith only [hKv_pos, hd_nn]
  have hY1_p00 : |Y₁.p00| ≤ M₁ * d := by
    rw [show Y₁ = Y.pushforward (shearY v) 1 from rfl, pushforward_shearY_p00]
    linarith only [hp00, hd_nn, h4M1]
  have hY1_p10 : |Y₁.p10| ≤ M₁ * d := by
    rw [show Y₁ = Y.pushforward (shearY v) 1 from rfl, pushforward_shearY_p10]
    have h2 : |Y.p10 - v * Y.p01| ≤ |Y.p10| + |v| * |Y.p01| := (abs_sub _ _).trans (by rw [abs_mul])
    have h3 : |v| * |Y.p01| ≤ (Kv * d) * 2 := mul_le_mul hv_abs hp01_ub (abs_nonneg _) (by positivity)
    linarith only [hp10, hd_nn, h2, h3, h4M2]
  have hY1_p01 : |Y₁.p01 + 1| ≤ M₁ * d := by
    rw [show Y₁ = Y.pushforward (shearY v) 1 from rfl, pushforward_shearY_p01]
    linarith only [hp01, hd_nn, h4M1]
  have hY1_p20_diff : |Y₁.p20 - Y.p20| ≤ 2 * Kv * d ^ 2 := by
    rw [pushforward_shearY_p20]
    rw [show Y.p20 - Y.p11 * v + Y.p02 * v ^ 2 - Y.p20 = -(Y.p11 * v) + Y.p02 * v ^ 2 by ring]
    have h1 : |-(Y.p11 * v) + Y.p02 * v ^ 2| ≤ |Y.p11| * |v| + |Y.p02| * v ^ 2 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg v)]
    have h2 : |Y.p11| * |v| ≤ d * (Kv * d) := mul_le_mul hp11 hv_abs (abs_nonneg v) hd_nn
    have h3 : |Y.p02| * v ^ 2 ≤ d * (Kv * d) := mul_le_mul hp02 hv2_le (sq_nonneg v) hd_nn
    linarith only [h1, h2, h3]
  have hY1_p20_B0 : |Y₁.p20 - B₀| ≤ M₁ * d := by
    have htri := abs_add_le (Y₁.p20 - Y.p20) (Y.p20 - B₀)
    rw [show Y₁.p20 - Y.p20 + (Y.p20 - B₀) = Y₁.p20 - B₀ by ring] at htri
    have hd2 : d ^ 2 ≤ d := by nlinarith only [hd_nn, hd_le]
    have h2kv : 2 * Kv * d ^ 2 ≤ 2 * (Kv * d) := by nlinarith only [hd2, hKv_pos]
    linarith only [htri, hY1_p20_diff, hp20, hd_nn, h2kv, h4M2]
  have hY1_p11 : |Y₁.p11| ≤ M₁ * d := by
    rw [show Y₁ = Y.pushforward (shearY v) 1 from rfl, pushforward_shearY_p11]
    have h2 : |Y.p11 - 2 * Y.p02 * v| ≤ |Y.p11| + 2 * |Y.p02| * |v| := by
      refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h3 : |Y.p02| * |v| ≤ d * 1 := mul_le_mul hp02 hv_le1 (abs_nonneg v) hd_nn
    linarith only [hp11, hd_nn, h2, h3, h4M1]
  have hY1_p02 : |Y₁.p02| ≤ M₁ * d := by
    rw [show Y₁ = Y.pushforward (shearY v) 1 from rfl, pushforward_shearY_p02]
    linarith only [hp02, hd_nn, h4M1]
  have hY1_q00 : |Y₁.q00| ≤ M₁ * d := by
    rw [show Y₁ = Y.pushforward (shearY v) 1 from rfl, pushforward_shearY_q00]
    have h2 : |Y.q00 + v * Y.p00| ≤ |Y.q00| + |v| * |Y.p00| := (abs_add_le _ _).trans (by rw [abs_mul])
    have h3 : |v| * |Y.p00| ≤ 1 * d := mul_le_mul hv_le1 hp00 (abs_nonneg _) zero_le_one
    linarith only [hq00, hd_nn, h2, h3, h4M1]
  have hY1_q10 : |Y₁.q10 - 1| ≤ M₁ * d := by
    rw [show Y₁ = Y.pushforward (shearY v) 1 from rfl, pushforward_shearY_q10]
    rw [show Y.q10 - v * Y.q01 + v * Y.p10 - v ^ 2 * Y.p01 - 1 =
      (Y.q10 - 1) - v * Y.q01 + v * Y.p10 - v ^ 2 * Y.p01 by ring]
    have htri : |(Y.q10 - 1) - v * Y.q01 + v * Y.p10 - v ^ 2 * Y.p01| ≤
        |Y.q10 - 1| + |v| * |Y.q01| + |v| * |Y.p10| + v ^ 2 * |Y.p01| := by
      have t1 := abs_sub ((Y.q10 - 1) - v * Y.q01 + v * Y.p10) (v ^ 2 * Y.p01)
      have t2 := abs_add_le ((Y.q10 - 1) - v * Y.q01) (v * Y.p10)
      have t3 := abs_sub (Y.q10 - 1) (v * Y.q01)
      rw [abs_mul, abs_of_nonneg (sq_nonneg v)] at t1
      rw [abs_mul] at t2 t3
      linarith only [t1, t2, t3]
    have ha : |v| * |Y.q01| ≤ 1 * d := mul_le_mul hv_le1 hq01 (abs_nonneg _) zero_le_one
    have hb : |v| * |Y.p10| ≤ 1 * d := mul_le_mul hv_le1 hp10 (abs_nonneg _) zero_le_one
    have hc' : v ^ 2 * |Y.p01| ≤ (Kv * d) * 2 := mul_le_mul hv2_le hp01_ub (abs_nonneg _) (by positivity)
    linarith only [hq10, htri, ha, hb, hc', h4M2]
  have hY1_q01 : |Y₁.q01| ≤ M₁ * d := by
    rw [show Y₁ = Y.pushforward (shearY v) 1 from rfl, pushforward_shearY_q01]
    have h2 : |Y.q01 + v * Y.p01| ≤ |Y.q01| + |v| * |Y.p01| := (abs_add_le _ _).trans (by rw [abs_mul])
    have h3 : |v| * |Y.p01| ≤ (Kv * d) * 2 := mul_le_mul hv_abs hp01_ub (abs_nonneg _) (by positivity)
    linarith only [hq01, hd_nn, h2, h3, h4M2]
  have hY1_q11_diff : |Y₁.q11 - Y.q11| ≤ 5 * Kv * d ^ 2 := by
    rw [pushforward_shearY_q11]
    rw [show Y.q11 - 2 * Y.q02 * v + v * (Y.p11 - 2 * Y.p02 * v) - Y.q11 =
      -(2 * Y.q02 * v) + v * Y.p11 - 2 * Y.p02 * v ^ 2 by ring]
    have htri : |-(2 * Y.q02 * v) + v * Y.p11 - 2 * Y.p02 * v ^ 2| ≤
        2 * |Y.q02| * |v| + |v| * |Y.p11| + 2 * |Y.p02| * v ^ 2 := by
      have t1 := abs_sub (-(2 * Y.q02 * v) + v * Y.p11) (2 * Y.p02 * v ^ 2)
      have t2 := abs_add_le (-(2 * Y.q02 * v)) (v * Y.p11)
      rw [abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at t2
      rw [abs_mul] at t2
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (sq_nonneg v)] at t1
      linarith only [t1, t2]
    have ha : |Y.q02| * |v| ≤ d * (Kv * d) := mul_le_mul hq02 hv_abs (abs_nonneg v) hd_nn
    have hb : |v| * |Y.p11| ≤ (Kv * d) * d := mul_le_mul hv_abs hp11 (abs_nonneg _) (by positivity)
    have hc' : |Y.p02| * v ^ 2 ≤ d * (Kv * d) := mul_le_mul hp02 hv2_le (sq_nonneg v) hd_nn
    have hmul : d * (Kv * d) = Kv * d ^ 2 := by ring
    have hmul2 : Kv * d * d = Kv * d ^ 2 := by ring
    linarith only [htri, ha, hb, hc', hmul, hmul2]
  have hY1_q11 : |Y₁.q11 - 1| ≤ M₁ * d := by
    have htri := abs_add_le (Y₁.q11 - Y.q11) (Y.q11 - 1)
    rw [show Y₁.q11 - Y.q11 + (Y.q11 - 1) = Y₁.q11 - 1 by ring] at htri
    have hd2 : d ^ 2 ≤ d := by nlinarith only [hd_nn, hd_le]
    have h5kv : 5 * Kv * d ^ 2 ≤ 5 * (Kv * d) := by nlinarith only [hd2, hKv_pos]
    linarith only [htri, hY1_q11_diff, hq11, h5kv, h4M3]
  have hY1_q02 : |Y₁.q02| ≤ M₁ * d := by
    rw [show Y₁ = Y.pushforward (shearY v) 1 from rfl, pushforward_shearY_q02]
    have h2 : |Y.q02 + v * Y.p02| ≤ |Y.q02| + |v| * |Y.p02| := (abs_add_le _ _).trans (by rw [abs_mul])
    have h3 : |v| * |Y.p02| ≤ 1 * d := mul_le_mul hv_le1 hp02 (abs_nonneg _) zero_le_one
    linarith only [hq02, hd_nn, h2, h3, h4M1]
  exact ⟨hY1_p00, hY1_p10, hY1_p01, hY1_p20_B0, hY1_p20_diff, hY1_p11, hY1_p02,
         hY1_q00, hY1_q10, hY1_q01, hY1_q11, hY1_q11_diff, hY1_q02⟩

private lemma midAffine_eval_bound {B₀ M₁ L₂ d : ℝ}
    (hL2 : L₂ = 1200 * (1 + |B₀|) * M₁) (hM1_pos : 0 < M₁) (hd_nn : 0 ≤ d)
    (hM1_d : M₁ * d ≤ 1 / 128) {Y₁ : QuadField} (hY1_q20 : Y₁.q20 = 0)
    (hp00_1 : |Y₁.p00| ≤ M₁ * d) (hp10_1 : |Y₁.p10| ≤ M₁ * d)
    (hp01_1 : |Y₁.p01 + 1| ≤ M₁ * d) (hp20_1 : |Y₁.p20 - B₀| ≤ M₁ * d)
    (hp11_1 : |Y₁.p11| ≤ M₁ * d) (hp02_1 : |Y₁.p02| ≤ M₁ * d)
    (hq11_1 : |Y₁.q11 - 1| ≤ M₁ * d) :
    let n := Y₁.q10
    let j := Y₁.q11
    let d₀ := Y₁.q00 - Y₁.q01 * (n / j) + Y₁.q02 * (n / j) ^ 2
    let d₁ := Y₁.q01 - 2 * Y₁.q02 * (n / j)
    let d₂ := Y₁.q02
    ∀ hj : j ≠ 0,
      |d₀| ≤ 7 * M₁ * d → |d₁| ≤ 5 * M₁ * d → |d₂| ≤ M₁ * d →
      |n / j - 1| ≤ 4 * M₁ * d → |1 / j - 1| ≤ 2 * M₁ * d →
      ∀ X q : ℝ, |X| ≤ 1 → |q| ≤ 1 →
        let Y₂ := Y₁.pushforward (midAffine n j d₁ d₂ hj) 1
        |(Y₂.eval (X, q)).1 - (1 - q + B₀ * X ^ 2)| ≤ (L₂ / 4) * d := by
  intro n j d₀ d₁ d₂ hj hd0_abs hd1_abs hd2_abs hnj_diff hj_inv_diff X q hX hq Y₂
  have hj_lo : 1 / 2 ≤ j := by linarith only [(abs_le.1 hq11_1).1, hM1_d]
  have hj_pos : 0 < j := by linarith only [hj_lo]
  have hnj_abs : |n / j| ≤ 2 := by
    have h1 : |n / j - 1| ≤ 1 := hnj_diff.trans (by linarith only [hM1_d])
    have h2 := (abs_sub_abs_le_abs_sub (n / j) 1).trans h1
    rw [abs_one] at h2; linarith only [h2]
  have hY2_q : ∀ X' q' : ℝ, (Y₂.eval (X', q')).2 = X' * q' + d₀ :=
    midAffine_pushforward_q hY1_q20 hj
  set x := (X - d₁ - d₂ * q) / j
  set y₁ := q - n / j
  have hd1_1 : |d₁| ≤ 1 := hd1_abs.trans (by linarith only [hM1_d])
  have hd2_1 : |d₂| ≤ 1 := hd2_abs.trans (by linarith only [hM1_d])
  have hx_le : |x| ≤ 6 := by
    have hnum : |X - d₁ - d₂ * q| ≤ 3 := by
      have t1 := abs_sub (X - d₁) (d₂ * q)
      have t2 := abs_sub X d₁
      rw [abs_mul] at t1
      have hdq : |d₂| * |q| ≤ 1 * 1 := mul_le_mul hd2_1 hq (abs_nonneg _) zero_le_one
      linarith only [t1, t2, hX, hd1_1, hdq]
    dsimp [x]; rw [abs_div, abs_of_pos hj_pos, div_le_iff₀ hj_pos]
    linarith only [hnum, hj_lo]
  have hy1_le : |y₁| ≤ 3 := by
    have htri := abs_sub q (n / j)
    dsimp [y₁]; linarith only [htri, hq, hnj_abs]
  have hx_sub_X : |x - X| ≤ 14 * M₁ * d := by
    have heq : x - X = X * (1 / j - 1) - (d₁ + d₂ * q) / j := by
      dsimp [x]; field_simp [hj]; ring
    rw [heq]
    have htri := abs_sub (X * (1 / j - 1)) ((d₁ + d₂ * q) / j)
    rw [abs_mul, abs_div, abs_of_pos hj_pos] at htri
    have ha : |X| * |1 / j - 1| ≤ 1 * (2 * M₁ * d) :=
      mul_le_mul hX hj_inv_diff (abs_nonneg _) zero_le_one
    have hb : |d₁ + d₂ * q| ≤ 6 * M₁ * d := by
      have t1 := abs_add_le d₁ (d₂ * q)
      rw [abs_mul] at t1
      have hm := mul_le_mul hd2_abs hq (abs_nonneg _) (by positivity)
      linarith only [t1, hd1_abs, hm]
    have hc' : |d₁ + d₂ * q| / j ≤ 12 * M₁ * d := by
      rw [div_le_iff₀ hj_pos]
      have hmul : (12 * M₁ * d) * (1 / 2) ≤ (12 * M₁ * d) * j :=
        mul_le_mul_of_nonneg_left hj_lo (by positivity)
      linarith only [hb, hmul]
    linarith only [htri, ha, hc']
  have hy1_sub : |y₁ - (q - 1)| ≤ 4 * M₁ * d := by
    have heq : y₁ - (q - 1) = -(n / j - 1) := by dsimp [y₁]; ring
    rw [heq, abs_neg]; exact hnj_diff
  have hev_Y2 : (Y₂.eval (X, q)).1 = j * (Y₁.eval (x, y₁)).1 + d₂ * (X * q + d₀) := by
    rw [QuadField.pushforward_eval]
    have hsymm : (midAffine n j d₁ d₂ hj).symm (X, q) = (x, y₁) := rfl
    rw [hsymm, one_smul]
    dsimp [midAffine]
    have hq2 := QuadField.pushforward_eval (midAffine n j d₁ d₂ hj) 1 Y₁ (X, q)
    have hq2' : (Y₁.eval (x, y₁)).2 = X * q + d₀ := by
      have := congrArg Prod.snd hq2
      rw [hsymm, one_smul] at this
      dsimp [midAffine] at this
      rw [← hY2_q X q]
      exact this.symm
    rw [hq2']
  have hY1_diff : |(Y₁.eval (x, y₁)).1 - (-y₁ + B₀ * x ^ 2)| ≤ 73 * M₁ * d := by
    have heq : (Y₁.eval (x, y₁)).1 - (-y₁ + B₀ * x ^ 2) =
        Y₁.p00 + Y₁.p10 * x + (Y₁.p01 + 1) * y₁ + (Y₁.p20 - B₀) * x ^ 2 +
        Y₁.p11 * x * y₁ + Y₁.p02 * y₁ ^ 2 := by
      dsimp [QuadField.eval]; ring
    rw [heq]
    have hx2 : x ^ 2 ≤ 36 := by rw [← sq_abs x]; nlinarith only [hx_le, abs_nonneg x]
    have hy2 : y₁ ^ 2 ≤ 9 := by rw [← sq_abs y₁]; nlinarith only [hy1_le, abs_nonneg y₁]
    have hxy : |x * y₁| ≤ 18 := by
      rw [abs_mul]
      exact (mul_le_mul hx_le hy1_le (abs_nonneg _) (by positivity)).trans_eq (by norm_num)
    have t1 := abs_add_le (Y₁.p00 + Y₁.p10 * x + (Y₁.p01 + 1) * y₁ + (Y₁.p20 - B₀) * x ^ 2 + Y₁.p11 * x * y₁) (Y₁.p02 * y₁ ^ 2)
    have t2 := abs_add_le (Y₁.p00 + Y₁.p10 * x + (Y₁.p01 + 1) * y₁ + (Y₁.p20 - B₀) * x ^ 2) (Y₁.p11 * x * y₁)
    have t3 := abs_add_le (Y₁.p00 + Y₁.p10 * x + (Y₁.p01 + 1) * y₁) ((Y₁.p20 - B₀) * x ^ 2)
    have t4 := abs_add_le (Y₁.p00 + Y₁.p10 * x) ((Y₁.p01 + 1) * y₁)
    have t5 := abs_add_le Y₁.p00 (Y₁.p10 * x)
    rw [abs_mul] at t5 t4; rw [abs_mul, abs_of_nonneg (sq_nonneg x)] at t3
    rw [abs_mul, abs_of_nonneg (sq_nonneg y₁)] at t1
    have m1 : |Y₁.p10| * |x| ≤ (M₁ * d) * 6 := mul_le_mul hp10_1 hx_le (abs_nonneg _) (by positivity)
    have m2 : |Y₁.p01 + 1| * |y₁| ≤ (M₁ * d) * 3 := mul_le_mul hp01_1 hy1_le (abs_nonneg _) (by positivity)
    have m3 : |Y₁.p20 - B₀| * x ^ 2 ≤ (M₁ * d) * 36 := mul_le_mul hp20_1 hx2 (sq_nonneg _) (by positivity)
    have hm4 : |Y₁.p11| * |x * y₁| ≤ (M₁ * d) * 18 := mul_le_mul hp11_1 hxy (abs_nonneg _) (by positivity)
    have hm4' : |Y₁.p11 * x * y₁| ≤ (M₁ * d) * 18 := by
      rw [mul_assoc, abs_mul]; exact hm4
    have hm5 : |Y₁.p02| * y₁ ^ 2 ≤ (M₁ * d) * 9 := mul_le_mul hp02_1 hy2 (sq_nonneg _) (by positivity)
    have h73 : 73 * M₁ * d = M₁ * d + (M₁ * d) * 6 + (M₁ * d) * 3 + (M₁ * d) * 36 +
        (M₁ * d) * 18 + (M₁ * d) * 9 := by ring
    linarith only [t1, t2, t3, t4, t5, hp00_1, m1, m2, m3, hm4', hm5, h73]
  have hXB_diff : |(-y₁ + B₀ * x ^ 2) - (1 - q + B₀ * X ^ 2)| ≤ (4 + 98 * |B₀|) * M₁ * d := by
    have heq : (-y₁ + B₀ * x ^ 2) - (1 - q + B₀ * X ^ 2) = -(y₁ - (q - 1)) + B₀ * (x + X) * (x - X) := by ring
    rw [heq]
    have htri := abs_add_le (-(y₁ - (q - 1))) (B₀ * (x + X) * (x - X))
    rw [abs_neg, abs_mul, abs_mul] at htri
    have hsum : |x + X| ≤ 7 := (abs_add_le x X).trans (by linarith only [hx_le, hX])
    have hm : |B₀| * |x + X| * |x - X| ≤ |B₀| * 7 * (14 * M₁ * d) := by
      have h1 : |B₀| * |x + X| ≤ |B₀| * 7 := mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
      exact mul_le_mul h1 hx_sub_X (abs_nonneg _) (by positivity)
    have hmul : (4 + 98 * |B₀|) * M₁ * d = 4 * M₁ * d + |B₀| * 7 * (14 * M₁ * d) := by ring
    linarith only [htri, hy1_sub, hm, hmul]
  have hY1_abs : |(Y₁.eval (x, y₁)).1| ≤ 4 + 36 * |B₀| := by
    have h1 : |(-y₁ + B₀ * x ^ 2)| ≤ 3 + 36 * |B₀| := by
      have htri := abs_add_le (-y₁) (B₀ * x ^ 2)
      rw [abs_neg, abs_mul, abs_of_nonneg (sq_nonneg x)] at htri
      have hx2 : x ^ 2 ≤ 36 := by rw [← sq_abs x]; nlinarith only [hx_le, abs_nonneg x]
      have hm := mul_le_mul_of_nonneg_left hx2 (abs_nonneg B₀)
      linarith only [htri, hy1_le, hm]
    have h2 : |(Y₁.eval (x, y₁)).1 - (-y₁ + B₀ * x ^ 2)| ≤ 1 := by
      linarith only [hY1_diff, hM1_d]
    have h3 := (abs_sub_abs_le_abs_sub (Y₁.eval (x, y₁)).1 (-y₁ + B₀ * x ^ 2)).trans h2
    linarith only [h1, h3]
  rw [hev_Y2]
  have hsplit : j * (Y₁.eval (x, y₁)).1 + d₂ * (X * q + d₀) - (1 - q + B₀ * X ^ 2) =
      (j - 1) * (Y₁.eval (x, y₁)).1 +
      ((Y₁.eval (x, y₁)).1 - (-y₁ + B₀ * x ^ 2)) +
      ((-y₁ + B₀ * x ^ 2) - (1 - q + B₀ * X ^ 2)) +
      d₂ * (X * q + d₀) := by ring
  rw [hsplit]
  have t1 := abs_add_le ((j - 1) * (Y₁.eval (x, y₁)).1 + ((Y₁.eval (x, y₁)).1 - (-y₁ + B₀ * x ^ 2)) +
    ((-y₁ + B₀ * x ^ 2) - (1 - q + B₀ * X ^ 2))) (d₂ * (X * q + d₀))
  have t2 := abs_add_le ((j - 1) * (Y₁.eval (x, y₁)).1 + ((Y₁.eval (x, y₁)).1 - (-y₁ + B₀ * x ^ 2)))
    ((-y₁ + B₀ * x ^ 2) - (1 - q + B₀ * X ^ 2))
  have t3 := abs_add_le ((j - 1) * (Y₁.eval (x, y₁)).1) ((Y₁.eval (x, y₁)).1 - (-y₁ + B₀ * x ^ 2))
  rw [abs_mul] at t1
  have hm1 : |j - 1| * |(Y₁.eval (x, y₁)).1| ≤ (M₁ * d) * (4 + 36 * |B₀|) :=
    mul_le_mul hq11_1 hY1_abs (abs_nonneg _) (by positivity)
  have hm1' : |(j - 1) * (Y₁.eval (x, y₁)).1| ≤ (M₁ * d) * (4 + 36 * |B₀|) := by
    rw [abs_mul]; exact hm1
  have hXq : |X * q + d₀| ≤ 2 := by
    have hd0_1 : |d₀| ≤ 1 := hd0_abs.trans (by linarith only [hM1_d])
    have ha := abs_add_le (X * q) d₀
    rw [abs_mul] at ha
    have hm := mul_le_mul hX hq (abs_nonneg _) zero_le_one
    linarith only [ha, hm, hd0_1]
  have hm2 : |d₂| * |X * q + d₀| ≤ (M₁ * d) * 2 := mul_le_mul hd2_abs hXq (abs_nonneg _) (by positivity)
  have hsum_L : (83 + 134 * |B₀|) * M₁ * d ≤ (L₂ / 4) * d := by
    rw [hL2]
    have hcoef : (83 + 134 * |B₀|) * M₁ ≤ 1200 * (1 + |B₀|) * M₁ / 4 := by
      have : (83 + 134 * |B₀|) ≤ 300 * (1 + |B₀|) := by linarith only [abs_nonneg B₀]
      nlinarith only [this, hM1_pos]
    exact (mul_le_mul_of_nonneg_right hcoef hd_nn).trans_eq (by ring)
  have hsum_eq : (83 + 134 * |B₀|) * M₁ * d =
      (M₁ * d) * (4 + 36 * |B₀|) + 73 * M₁ * d + (4 + 98 * |B₀|) * M₁ * d + (M₁ * d) * 2 := by ring
  linarith only [t1, t2, t3, hm1', hY1_diff, hXB_diff, hm2, hsum_L, hsum_eq]

private lemma chartNorm_scalar_bounds
    {B₀ Kv M₁ L₂ C d v n j d₀ d₁ d₂ c₀ c₁ Yp20 Yq11 Y1p20 Y2p02 Y2p10 Y2p11 Y2p20 : ℝ}
    (hKv_pos : 0 < Kv) (hM1_pos : 0 < M₁) (hL2_pos : 0 < L₂)
    (hM1_le_L2 : M₁ ≤ L₂) (hKv_le_M1 : Kv ≤ M₁)
    (hC : C = 128 * (L₂ + 1) ^ 2)
    (hd_nn : 0 ≤ d) (hv_abs : |v| ≤ Kv * d) (hv_le1 : |v| ≤ 1)
    (hj_lo : 1 / 2 ≤ j) (hj : j ≠ 0)
    (hc0_diff : |c₀ - 1| ≤ (L₂ / 4) * d) (hc1_diff : |c₁ - 1| ≤ (L₂ / 4) * d)
    (hc0_lo : 1 / 2 ≤ c₀) (hc0_hi : c₀ ≤ 2) (hc1_lo : 1 / 2 ≤ c₁) (hc1_hi : c₁ ≤ 2)
    (hd0_abs : |d₀| ≤ 7 * M₁ * d) (hd1_abs : |d₁| ≤ 5 * M₁ * d) (hd2_abs : |d₂| ≤ M₁ * d)
    (hnj_diff : |n / j - 1| ≤ 4 * M₁ * d) (hnj_abs : |n / j| ≤ 2) (hj_inv_diff : |1 / j - 1| ≤ 2 * M₁ * d)
    (hq11_1 : |j - 1| ≤ M₁ * d) (hq11_diff : |j - Yq11| ≤ 5 * Kv * d ^ 2)
    (hp20_diff : |Y1p20 - Yp20| ≤ 2 * Kv * d ^ 2) (hc_20 : |Yp20 - B₀| ≤ d)
    (hY2_p02 : |Y2p02| ≤ (L₂ / 2) * d) (hY2_p10 : |Y2p10| ≤ (L₂ / 4) * d)
    (hY2_p11 : |Y2p11| ≤ L₂ * d) (hY2_p20 : |Y2p20 - B₀| ≤ (L₂ / 2) * d)
    (hY2_p20_exact : Y2p20 = Y1p20 / j) :
    |(2 * Y2p20 - 1) - (2 * B₀ - 1)| ≤ C * d ∧
    |c₀ * (-Y2p02) / c₁ ^ 2| ≤ C * d ∧
    |Y2p11 * Real.sqrt c₀ / c₁| ≤ C * d ∧
    |Y2p10 / Real.sqrt c₀| ≤ C * d ∧
    |c₁ * d₀ / (c₀ * Real.sqrt c₀)| ≤ C * d ∧
    ‖((d₁ + d₂ * (n / j)) / Real.sqrt c₀, c₁ * (n / j) / c₀ - 1)‖ ≤ C * d ∧
    ‖((j + d₂ * v) / Real.sqrt c₀ - 1, c₁ * v / c₀)‖ ≤ C * d ∧
    ‖(d₂ / Real.sqrt c₀, c₁ / c₀ - 1)‖ ≤ C * d ∧
    |((2 * Y2p20 - 1) - (2 * B₀ - 1)) - (2 * (Yp20 - B₀) - (Yq11 - 1))| ≤
      C * (d ^ 2 + |B₀ - 1 / 2| * d) := by
  have hc0_pos : 0 < c₀ := by linarith only [hc0_lo]
  have hc1_pos : 0 < c₁ := by linarith only [hc1_lo]
  have hrt_lo : 1 / 2 ≤ Real.sqrt c₀ := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact Real.sqrt_le_sqrt (by linarith only [hc0_lo])
  have hrt_hi : Real.sqrt c₀ ≤ 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by linarith only [hc0_hi])
  have hrt_pos : 0 < Real.sqrt c₀ := Real.sqrt_pos.2 hc0_pos
  have hL_C : L₂ ≤ C := by rw [hC]; nlinarith only [hL2_pos.le]
  have hC_nn : 0 ≤ C := by rw [hC]; positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show (2 * Y2p20 - 1) - (2 * B₀ - 1) = 2 * (Y2p20 - B₀) by ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 : 2 * (L₂ / 2) ≤ C := by linarith only [hL_C]
    have h2 : 2 * (L₂ / 2) * d ≤ C * d := (mul_le_mul_of_nonneg_right h1 hd_nn).trans_eq (by ring)
    nlinarith only [hY2_p20, h2]
  · rw [abs_div, abs_mul, abs_neg, abs_sq]
    have hc1_sq : (1 / 4 : ℝ) ≤ c₁ ^ 2 := by nlinarith only [hc1_lo]
    have hnum : |c₀| * |Y2p02| ≤ 2 * ((L₂ / 2) * d) := by
      rw [abs_of_pos hc0_pos]
      exact mul_le_mul hc0_hi hY2_p02 (abs_nonneg _) (by positivity)
    rw [div_le_iff₀ (by positivity)]
    have hL4 : L₂ ≤ C * (1 / 4) := by rw [hC]; nlinarith only [hL2_pos.le]
    have h2 : L₂ * d ≤ (C * d) * (1 / 4) := (mul_le_mul_of_nonneg_right hL4 hd_nn).trans_eq (by ring)
    have h3 : (C * d) * (1 / 4) ≤ (C * d) * c₁ ^ 2 :=
      mul_le_mul_of_nonneg_left hc1_sq (mul_nonneg hC_nn hd_nn)
    linarith only [hnum, h2, h3]
  · rw [abs_div, abs_mul, abs_of_pos hrt_pos, abs_of_pos hc1_pos, div_le_iff₀ hc1_pos]
    have hnum : |Y2p11| * Real.sqrt c₀ ≤ (L₂ * d) * 2 :=
      mul_le_mul hY2_p11 hrt_hi (Real.sqrt_nonneg _) (by positivity)
    have hL2C : 2 * L₂ ≤ C * (1 / 2) := by rw [hC]; nlinarith only [hL2_pos.le]
    have hC' : 2 * L₂ * d ≤ C * d * (1 / 2) := (mul_le_mul_of_nonneg_right hL2C hd_nn).trans_eq (by ring)
    have hmul : C * d * (1 / 2) ≤ C * d * c₁ :=
      mul_le_mul_of_nonneg_left hc1_lo (mul_nonneg hC_nn hd_nn)
    linarith only [hnum, hC', hmul]
  · rw [abs_div, abs_of_pos hrt_pos, div_le_iff₀ hrt_pos]
    have hL4C : L₂ / 4 ≤ C * (1 / 2) := by rw [hC]; nlinarith only [hL2_pos.le]
    have hC' : (L₂ / 4) * d ≤ C * d * (1 / 2) := (mul_le_mul_of_nonneg_right hL4C hd_nn).trans_eq (by ring)
    have hmul : C * d * (1 / 2) ≤ C * d * Real.sqrt c₀ :=
      mul_le_mul_of_nonneg_left hrt_lo (mul_nonneg hC_nn hd_nn)
    linarith only [hY2_p10, hC', hmul]
  · have hden_pos : 0 < c₀ * Real.sqrt c₀ := by positivity
    rw [abs_div, abs_mul, abs_of_pos hc1_pos, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
    have hden_lo : 1 / 4 ≤ c₀ * Real.sqrt c₀ := by nlinarith only [hc0_lo, hrt_lo]
    have hnum : c₁ * |d₀| ≤ 2 * (7 * M₁ * d) :=
      mul_le_mul hc1_hi hd0_abs (abs_nonneg _) (by positivity)
    have hM14C : 14 * M₁ ≤ C * (1 / 4) := by rw [hC]; nlinarith only [hM1_le_L2, hL2_pos.le]
    have hC' : 14 * M₁ * d ≤ C * d * (1 / 4) := (mul_le_mul_of_nonneg_right hM14C hd_nn).trans_eq (by ring)
    have hmul : C * d * (1 / 4) ≤ C * d * (c₀ * Real.sqrt c₀) :=
      mul_le_mul_of_nonneg_left hden_lo (mul_nonneg hC_nn hd_nn)
    linarith only [hnum, hC', hmul]
  · have h1 : |(d₁ + d₂ * (n / j)) / Real.sqrt c₀| ≤ 14 * M₁ * d := by
      rw [abs_div, abs_of_pos hrt_pos, div_le_iff₀ hrt_pos]
      have ht := abs_add_le d₁ (d₂ * (n / j))
      rw [abs_mul] at ht
      have hm := mul_le_mul hd2_abs hnj_abs (abs_nonneg _) (by positivity)
      have hmul : (14 * M₁ * d) * (1 / 2) ≤ (14 * M₁ * d) * Real.sqrt c₀ :=
        mul_le_mul_of_nonneg_left hrt_lo (by positivity)
      linarith only [ht, hd1_abs, hm, hmul]
    have h2 : |c₁ * (n / j) / c₀ - 1| ≤ 18 * L₂ * d := by
      rw [show c₁ * (n / j) / c₀ - 1 =
        (c₁ * (n / j - 1) + (c₁ - 1) - (c₀ - 1)) / c₀ by field_simp [hc0_pos.ne']; ring]
      rw [abs_div, abs_of_pos hc0_pos, div_le_iff₀ hc0_pos]
      have t1 := abs_sub (c₁ * (n / j - 1) + (c₁ - 1)) (c₀ - 1)
      have t2 := abs_add_le (c₁ * (n / j - 1)) (c₁ - 1)
      rw [abs_mul, abs_of_pos hc1_pos] at t2
      have hm := mul_le_mul hc1_hi hnj_diff (abs_nonneg _) (by positivity)
      have hM : 2 * (4 * M₁ * d) ≤ 8 * (L₂ * d) := by
        have := mul_le_mul_of_nonneg_right hM1_le_L2 hd_nn
        linarith only [this, show 2 * (4 * M₁ * d) = 8 * (M₁ * d) by ring]
      have hL4 : (L₂ / 4) * d = (1 / 4) * (L₂ * d) := by ring
      have h18 : (18 * L₂ * d) * (1 / 2) = 9 * (L₂ * d) := by ring
      have hmul : (18 * L₂ * d) * (1 / 2) ≤ (18 * L₂ * d) * c₀ :=
        mul_le_mul_of_nonneg_left hc0_lo (by positivity)
      linarith only [t1, t2, hm, hc1_diff, hc0_diff, hM, hL4, h18, hmul, mul_nonneg hL2_pos.le hd_nn]
    refine norm_vec2_le_abs.trans ?_
    have hM : 14 * M₁ * d ≤ 14 * L₂ * d :=
      mul_le_mul_of_nonneg_right (show 14 * M₁ ≤ 14 * L₂ by linarith only [hM1_le_L2]) hd_nn
    have h32 : 32 * L₂ ≤ C := by rw [hC]; nlinarith only [hL2_pos.le]
    have hC' : 32 * L₂ * d ≤ C * d := mul_le_mul_of_nonneg_right h32 hd_nn
    have hsum : 14 * L₂ * d + 18 * L₂ * d = 32 * L₂ * d := by ring
    linarith only [h1, h2, hM, hC', hsum]
  · have hsqrt_diff : |Real.sqrt c₀ - 1| ≤ (L₂ / 4) * d := by
      have heq : Real.sqrt c₀ - 1 = (c₀ - 1) / (Real.sqrt c₀ + 1) := by
        have hpos : Real.sqrt c₀ + 1 ≠ 0 := by positivity
        rw [eq_div_iff hpos]
        linear_combination Real.sq_sqrt hc0_pos.le
      rw [heq, abs_div, abs_of_pos (by positivity : 0 < Real.sqrt c₀ + 1), div_le_iff₀ (by positivity)]
      have h1 : 1 ≤ Real.sqrt c₀ + 1 := by linarith only [hrt_pos]
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (L₂ / 4) * d)
      linarith only [hc0_diff, hmul]
    have h1 : |(j + d₂ * v) / Real.sqrt c₀ - 1| ≤ 6 * L₂ * d := by
      rw [show (j + d₂ * v) / Real.sqrt c₀ - 1 =
        ((j - 1) + d₂ * v - (Real.sqrt c₀ - 1)) / Real.sqrt c₀ by field_simp [hrt_pos.ne']; ring]
      rw [abs_div, abs_of_pos hrt_pos, div_le_iff₀ hrt_pos]
      have t1 := abs_sub ((j - 1) + d₂ * v) (Real.sqrt c₀ - 1)
      have t2 := abs_add_le (j - 1) (d₂ * v)
      rw [abs_mul] at t2
      have hdv : |d₂| * |v| ≤ (M₁ * d) * 1 := mul_le_mul hd2_abs hv_le1 (abs_nonneg _) (by positivity)
      have hM : M₁ * d ≤ L₂ * d := mul_le_mul_of_nonneg_right hM1_le_L2 hd_nn
      have hL4 : (L₂ / 4) * d = (1 / 4) * (L₂ * d) := by ring
      have h6 : (6 * L₂ * d) * (1 / 2) = 3 * (L₂ * d) := by ring
      have hmul : (6 * L₂ * d) * (1 / 2) ≤ (6 * L₂ * d) * Real.sqrt c₀ :=
        mul_le_mul_of_nonneg_left hrt_lo (by positivity)
      linarith only [t1, t2, hdv, hq11_1, hsqrt_diff, hM, hL4, h6, hmul, mul_nonneg hL2_pos.le hd_nn]
    have h2 : |c₁ * v / c₀| ≤ 4 * M₁ * d := by
      rw [abs_div, abs_mul, abs_of_pos hc1_pos, abs_of_pos hc0_pos, div_le_iff₀ hc0_pos]
      have hm1 : c₁ * |v| ≤ 2 * (M₁ * d) := by
        have hvM : |v| ≤ M₁ * d := hv_abs.trans (mul_le_mul_of_nonneg_right hKv_le_M1 hd_nn)
        exact (mul_le_mul hc1_hi hvM (abs_nonneg _) (by positivity)).trans_eq (by ring)
      have hmul : (4 * M₁ * d) * (1 / 2) ≤ (4 * M₁ * d) * c₀ :=
        mul_le_mul_of_nonneg_left hc0_lo (by positivity)
      linarith only [hm1, hmul]
    refine norm_vec2_le_abs.trans ?_
    have hM : 4 * M₁ * d ≤ 4 * L₂ * d :=
      mul_le_mul_of_nonneg_right (show 4 * M₁ ≤ 4 * L₂ by linarith only [hM1_le_L2]) hd_nn
    have h10 : 10 * L₂ ≤ C := by rw [hC]; nlinarith only [hL2_pos.le]
    have hC' : 10 * L₂ * d ≤ C * d := mul_le_mul_of_nonneg_right h10 hd_nn
    have hsum : 6 * L₂ * d + 4 * L₂ * d = 10 * L₂ * d := by ring
    linarith only [h1, h2, hM, hC', hsum]
  · have h1 : |d₂ / Real.sqrt c₀| ≤ 2 * M₁ * d := by
      rw [abs_div, abs_of_pos hrt_pos, div_le_iff₀ hrt_pos]
      have hmul : (2 * M₁ * d) * (1 / 2) ≤ (2 * M₁ * d) * Real.sqrt c₀ :=
        mul_le_mul_of_nonneg_left hrt_lo (by positivity)
      linarith only [hd2_abs, hmul]
    have h2 : |c₁ / c₀ - 1| ≤ L₂ * d := by
      rw [show c₁ / c₀ - 1 = ((c₁ - 1) - (c₀ - 1)) / c₀ by field_simp [hc0_pos.ne']; ring]
      rw [abs_div, abs_of_pos hc0_pos, div_le_iff₀ hc0_pos]
      have htri := abs_sub (c₁ - 1) (c₀ - 1)
      have hL4 : (L₂ / 4) * d = (1 / 4) * (L₂ * d) := by ring
      have hmul : (L₂ * d) * (1 / 2) ≤ (L₂ * d) * c₀ :=
        mul_le_mul_of_nonneg_left hc0_lo (by positivity)
      linarith only [htri, hc0_diff, hc1_diff, hL4, hmul]
    refine norm_vec2_le_abs.trans ?_
    have hM : 2 * M₁ * d ≤ 2 * L₂ * d :=
      mul_le_mul_of_nonneg_right (show 2 * M₁ ≤ 2 * L₂ by linarith only [hM1_le_L2]) hd_nn
    have h3 : 3 * L₂ ≤ C := by rw [hC]; nlinarith only [hL2_pos.le]
    have hC' : 3 * L₂ * d ≤ C * d := mul_le_mul_of_nonneg_right h3 hd_nn
    have hsum : 2 * L₂ * d + L₂ * d = 3 * L₂ * d := by ring
    linarith only [h1, h2, hM, hC', hsum]
  · have hNeq : (2 * Y2p20 - 1) - (2 * B₀ - 1) - (2 * (Yp20 - B₀) - (Yq11 - 1)) =
        2 * (Y1p20 - Yp20) / j +
        2 * (Yp20 - B₀) * (1 / j - 1) -
        (j - Yq11) +
        (1 - 2 * B₀) * (j - 1) / j +
        (j - 1) ^ 2 / j := by
      rw [hY2_p20_exact]; field_simp [hj]; ring
    rw [hNeq]
    have hj_pos : 0 < j := by linarith only [hj_lo]
    have h1 : |2 * (Y1p20 - Yp20) / j| ≤ 8 * Kv * d ^ 2 := by
      rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hj_pos,
        div_le_iff₀ hj_pos]
      have hmul : (8 * Kv * d ^ 2) * (1 / 2) ≤ (8 * Kv * d ^ 2) * j :=
        mul_le_mul_of_nonneg_left hj_lo (by positivity)
      linarith only [hp20_diff, hmul]
    have h2 : |2 * (Yp20 - B₀) * (1 / j - 1)| ≤ 4 * M₁ * d ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hm := mul_le_mul hc_20 hj_inv_diff (abs_nonneg _) hd_nn
      have hmul : d * (2 * M₁ * d) = 2 * M₁ * d ^ 2 := by ring
      linarith only [hm, hmul]
    have h3 : |j - Yq11| ≤ 5 * Kv * d ^ 2 := hq11_diff
    have h4 : |(1 - 2 * B₀) * (j - 1) / j| ≤ 4 * M₁ * |B₀ - 1 / 2| * d := by
      rw [show (1 - 2 * B₀) = -2 * (B₀ - 1 / 2) by ring, abs_div, abs_mul, abs_mul,
        abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hj_pos, div_le_iff₀ hj_pos]
      have hm := mul_le_mul_of_nonneg_left hq11_1 (abs_nonneg (B₀ - 1 / 2))
      have hmul : (4 * M₁ * |B₀ - 1 / 2| * d) * (1 / 2) ≤ (4 * M₁ * |B₀ - 1 / 2| * d) * j :=
        mul_le_mul_of_nonneg_left hj_lo (by positivity)
      have hre : 2 * (|B₀ - 1 / 2| * (M₁ * d)) = 2 * M₁ * |B₀ - 1 / 2| * d := by ring
      linarith only [hm, hmul, hre]
    have h5 : |(j - 1) ^ 2 / j| ≤ 2 * M₁ ^ 2 * d ^ 2 := by
      rw [abs_div, abs_of_pos hj_pos, abs_sq, div_le_iff₀ hj_pos]
      have hsq : |j - 1| ^ 2 ≤ (M₁ * d) ^ 2 :=
        sq_le_sq' (by linarith only [abs_nonneg (j - 1), hq11_1]) hq11_1
      rw [sq_abs] at hsq
      have hmul : (2 * M₁ ^ 2 * d ^ 2) * (1 / 2) ≤ (2 * M₁ ^ 2 * d ^ 2) * j :=
        mul_le_mul_of_nonneg_left hj_lo (by positivity)
      have hre : (M₁ * d) ^ 2 = M₁ ^ 2 * d ^ 2 := by ring
      linarith only [hsq, hmul, hre]
    have t1 := abs_add_le (2 * (Y1p20 - Yp20) / j + 2 * (Yp20 - B₀) * (1 / j - 1) - (j - Yq11) +
      (1 - 2 * B₀) * (j - 1) / j) ((j - 1) ^ 2 / j)
    have t2 := abs_add_le (2 * (Y1p20 - Yp20) / j + 2 * (Yp20 - B₀) * (1 / j - 1) - (j - Yq11))
      ((1 - 2 * B₀) * (j - 1) / j)
    have t3 := abs_sub (2 * (Y1p20 - Yp20) / j + 2 * (Yp20 - B₀) * (1 / j - 1)) (j - Yq11)
    have t4 := abs_add_le (2 * (Y1p20 - Yp20) / j) (2 * (Yp20 - B₀) * (1 / j - 1))
    have hC1 : 13 * Kv + 4 * M₁ + 2 * M₁ ^ 2 ≤ C := by
      rw [hC]; nlinarith only [hM1_le_L2, hKv_le_M1, hM1_pos.le, hL2_pos.le, hKv_pos.le]
    have hC2 : 4 * M₁ ≤ C := by
      rw [hC]; nlinarith only [hM1_le_L2, hM1_pos.le, hL2_pos.le]
    have hd2_C : (13 * Kv + 4 * M₁ + 2 * M₁ ^ 2) * d ^ 2 ≤ C * d ^ 2 :=
      mul_le_mul_of_nonneg_right hC1 (sq_nonneg d)
    have hd1_C : (4 * M₁ * |B₀ - 1 / 2| * d) ≤ C * (|B₀ - 1 / 2| * d) := by
      have hm := mul_le_mul_of_nonneg_right hC2 (mul_nonneg (abs_nonneg (B₀ - 1 / 2)) hd_nn)
      linarith only [hm]
    have hsum1 : 8 * Kv * d ^ 2 + 4 * M₁ * d ^ 2 + 5 * Kv * d ^ 2 + 2 * M₁ ^ 2 * d ^ 2 =
        (13 * Kv + 4 * M₁ + 2 * M₁ ^ 2) * d ^ 2 := by ring
    have hdist : C * (d ^ 2 + |B₀ - 1 / 2| * d) = C * d ^ 2 + C * (|B₀ - 1 / 2| * d) := by ring
    linarith only [t1, t2, t3, t4, h1, h2, h3, h4, h5, hd2_C, hd1_C, hsum1, hdist]

/-- Result of normalizing a nearby quadratic vector field into `chartField p k α b δ`. -/
structure ChartNormData (Y : QuadField) where
  p : ℝ
  k : ℝ
  α : ℝ
  b : ℝ
  δ : ℝ
  A : AffineEquiv ℝ (ℝ × ℝ) (ℝ × ℝ)
  c₀ : ℝ
  hc₀ : 0 < c₀
  pushforward_eq : Y.pushforward A (Real.sqrt c₀)⁻¹ = chartField p k α b δ

/-- Full 12-coefficient normalization theorem near `X_B B₀` (`B₀ < 1`), Section 2.1 + `(6.8)`. -/
theorem exists_chart_normalization {B₀ : ℝ} (hB₀ : B₀ < 1) :
    ∃ η > 0, ∃ C > 0, ∀ Y : QuadField, ‖Y - X_B B₀‖ < η →
      ∃ N : ChartNormData Y,
        |(N.p - (2 * B₀ - 1))| ≤ C * ‖Y - X_B B₀‖ ∧
        |N.k| ≤ C * ‖Y - X_B B₀‖ ∧
        |N.α| ≤ C * ‖Y - X_B B₀‖ ∧
        |N.b| ≤ C * ‖Y - X_B B₀‖ ∧
        |N.δ| ≤ C * ‖Y - X_B B₀‖ ∧
        ‖N.A (0, 0)‖ ≤ C * ‖Y - X_B B₀‖ ∧
        ‖N.A.linear (1, 0) - (1, 0)‖ ≤ C * ‖Y - X_B B₀‖ ∧
        ‖N.A.linear (0, 1) - (0, 1)‖ ≤ C * ‖Y - X_B B₀‖ ∧
        |(N.p - (2 * B₀ - 1)) - (2 * (Y.p20 - B₀) - (Y.q11 - 1))| ≤
          C * (‖Y - X_B B₀‖ ^ 2 + |B₀ - 1 / 2| * ‖Y - X_B B₀‖) := by
  have hB1 : 0 < 1 - B₀ := by linarith
  set Kv : ℝ := 4 / (1 - B₀)
  have hKv_pos : 0 < Kv := by positivity
  set M₁ : ℝ := 6 + 6 * Kv
  have hM1_pos : 0 < M₁ := by positivity
  set L₂ : ℝ := 1200 * (1 + |B₀|) * M₁
  have hL2_pos : 0 < L₂ := by positivity
  set η : ℝ := min ((1 - B₀) / 32) (min (1 / (128 * L₂)) (1 / 128))
  have hη_pos : 0 < η := by positivity
  have hη_1 : η ≤ (1 - B₀) / 16 := (min_le_left _ _).trans (by linarith)
  have hη_2 : η ≤ 1 / 64 := (min_le_right _ _).trans ((min_le_right _ _).trans (by norm_num))
  have hη_L2 : L₂ * η ≤ 1 / 128 := by
    have h1 : η ≤ 1 / (128 * L₂) := (min_le_right _ _).trans (min_le_left _ _)
    calc L₂ * η ≤ L₂ * (1 / (128 * L₂)) := mul_le_mul_of_nonneg_left h1 hL2_pos.le
      _ = 1 / 128 := by field_simp [hL2_pos.ne']
  have hM1_le_L2 : M₁ ≤ L₂ := by
    have : 0 ≤ |B₀| := abs_nonneg _
    dsimp [L₂]; nlinarith only [hM1_pos.le, this]
  have hKv_le_M1 : Kv ≤ M₁ := by dsimp [M₁]; linarith only [hKv_pos]
  set C : ℝ := 128 * (L₂ + 1) ^ 2
  refine ⟨η, hη_pos, C, by positivity, fun Y hY => ?_⟩
  set d := ‖Y - X_B B₀‖
  have hd_nn : 0 ≤ d := norm_nonneg _
  have hd_le_η : d ≤ η := hY.le
  have hd_le_64 : d ≤ 1 / 64 := hd_le_η.trans hη_2
  have hL2_d : L₂ * d ≤ 1 / 128 :=
    (mul_le_mul_of_nonneg_left hd_le_η hL2_pos.le).trans hη_L2
  have hM1_d : M₁ * d ≤ 1 / 128 :=
    (mul_le_mul_of_nonneg_right hM1_le_L2 hd_nn).trans hL2_d
  have hKv_d : Kv * d ≤ 1 / 128 :=
    (mul_le_mul_of_nonneg_right hKv_le_M1 hd_nn).trans hM1_d
  obtain ⟨v, hv_abs, hv_root⟩ := exists_shear_root hB₀ (hd_le_η.trans (le_min hη_1 hη_2))
  have hv_le1 : |v| ≤ 1 := by
    change |v| ≤ Kv * d at hv_abs
    linarith only [hv_abs, hKv_d]
  set Y₁ := Y.pushforward (shearY v) 1
  have hY1_q20 : Y₁.q20 = 0 := by rw [pushforward_shearY_q20]; exact hv_root
  have hsb := shearY_coeff_bounds hB1 rfl rfl hd_le_64 hv_abs hv_le1
  change |Y₁.p00| ≤ M₁ * d ∧ |Y₁.p10| ≤ M₁ * d ∧ |Y₁.p01 + 1| ≤ M₁ * d ∧
    |Y₁.p20 - B₀| ≤ M₁ * d ∧ |Y₁.p20 - Y.p20| ≤ 2 * Kv * d ^ 2 ∧ |Y₁.p11| ≤ M₁ * d ∧
    |Y₁.p02| ≤ M₁ * d ∧ |Y₁.q00| ≤ M₁ * d ∧ |Y₁.q10 - 1| ≤ M₁ * d ∧ |Y₁.q01| ≤ M₁ * d ∧
    |Y₁.q11 - 1| ≤ M₁ * d ∧ |Y₁.q11 - Y.q11| ≤ 5 * Kv * d ^ 2 ∧ |Y₁.q02| ≤ M₁ * d at hsb
  rcases hsb with ⟨hp00_1, hp10_1, hp01_1, hp20_1, hp20_diff, hp11_1, hp02_1,
                   hq00_1, hq10_1, hq01_1, hq11_1, hq11_diff, hq02_1⟩
  set n := Y₁.q10
  set j := Y₁.q11
  have hj_lo : 1 / 2 ≤ j := by linarith only [(abs_le.1 hq11_1).1, hM1_d]
  have hj : j ≠ 0 := by linarith only [hj_lo]
  have hj_inv_diff : |1 / j - 1| ≤ 2 * M₁ * d := by
    rw [show 1 / j - 1 = (1 - j) / j by field_simp [hj], abs_div, abs_sub_comm]
    have hja : |j| = j := abs_of_pos (by linarith only [hj_lo])
    rw [hja, div_le_iff₀ (by linarith only [hj_lo] : 0 < j)]
    have hmul : (2 * M₁ * d) * (1 / 2) ≤ (2 * M₁ * d) * j :=
      mul_le_mul_of_nonneg_left hj_lo (by positivity)
    linarith only [hq11_1, hmul]
  have hnj_diff : |n / j - 1| ≤ 4 * M₁ * d := by
    rw [show n / j - 1 = ((n - 1) - (j - 1)) / j by field_simp [hj]; ring, abs_div]
    have hja : |j| = j := abs_of_pos (by linarith only [hj_lo])
    rw [hja, div_le_iff₀ (by linarith only [hj_lo] : 0 < j)]
    have htri : |n - 1 - (j - 1)| ≤ 2 * M₁ * d := (abs_sub _ _).trans (by linarith only [hq10_1, hq11_1])
    have hmul : (4 * M₁ * d) * (1 / 2) ≤ (4 * M₁ * d) * j :=
      mul_le_mul_of_nonneg_left hj_lo (by positivity)
    linarith only [htri, hmul]
  have hnj_abs : |n / j| ≤ 2 := by
    have h1 : |n / j - 1| ≤ 1 := by linarith only [hnj_diff, hM1_d]
    have h2 := (abs_sub_abs_le_abs_sub (n / j) 1).trans h1
    rw [abs_one] at h2; linarith only [h2]
  set d₀ := Y₁.q00 - Y₁.q01 * (n / j) + Y₁.q02 * (n / j) ^ 2
  set d₁ := Y₁.q01 - 2 * Y₁.q02 * (n / j)
  set d₂ := Y₁.q02
  have hd0_abs : |d₀| ≤ 7 * M₁ * d := by
    have htri : |d₀| ≤ |Y₁.q00| + |Y₁.q01| * |n / j| + |Y₁.q02| * (n / j) ^ 2 := by
      have t1 := abs_add_le (Y₁.q00 - Y₁.q01 * (n / j)) (Y₁.q02 * (n / j) ^ 2)
      have t2 := abs_sub Y₁.q00 (Y₁.q01 * (n / j))
      rw [abs_mul] at t2
      rw [abs_mul, abs_of_nonneg (sq_nonneg (n / j))] at t1
      linarith only [t1, t2]
    have hnj2 : (n / j) ^ 2 ≤ 4 := by rw [← sq_abs (n / j)]; nlinarith only [hnj_abs, abs_nonneg (n / j)]
    have ha : |Y₁.q01| * |n / j| ≤ (M₁ * d) * 2 :=
      mul_le_mul hq01_1 hnj_abs (abs_nonneg _) (by positivity)
    have hb : |Y₁.q02| * (n / j) ^ 2 ≤ (M₁ * d) * 4 :=
      mul_le_mul hq02_1 hnj2 (sq_nonneg _) (by positivity)
    linarith only [htri, hq00_1, ha, hb]
  have hd1_abs : |d₁| ≤ 5 * M₁ * d := by
    have htri : |d₁| ≤ |Y₁.q01| + 2 * |Y₁.q02| * |n / j| := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have ha : |Y₁.q02| * |n / j| ≤ (M₁ * d) * 2 :=
      mul_le_mul hq02_1 hnj_abs (abs_nonneg _) (by positivity)
    linarith only [htri, hq01_1, ha]
  have hd2_abs : |d₂| ≤ M₁ * d := hq02_1
  set Y₂ := Y₁.pushforward (midAffine n j d₁ d₂ hj) 1
  have hY2_q : ∀ X q : ℝ, (Y₂.eval (X, q)).2 = X * q + d₀ :=
    midAffine_pushforward_q hY1_q20 hj
  have hY2_q_fields : Y₂.q00 = d₀ ∧ Y₂.q10 = 0 ∧ Y₂.q01 = 0 ∧
      Y₂.q20 = 0 ∧ Y₂.q11 = 1 ∧ Y₂.q02 = 0 := by
    have hq_poly : ∀ X q : ℝ,
        Y₂.q00 + Y₂.q10 * X + Y₂.q01 * q + Y₂.q20 * X ^ 2 + Y₂.q11 * X * q + Y₂.q02 * q ^ 2 =
          X * q + d₀ := hY2_q
    have q00 := hq_poly 0 0
    have q10 := hq_poly 1 0
    have qm10 := hq_poly (-1) 0
    have q01 := hq_poly 0 1
    have q0m1 := hq_poly 0 (-1)
    have q11 := hq_poly 1 1
    refine ⟨by linarith only [q00], by linarith only [q00, q10, qm10], by linarith only [q00, q01, q0m1],
      by linarith only [q00, q10, qm10], by linarith only [q00, q10, q01, q11], by linarith only [q00, q01, q0m1]⟩
  have hY2_eval_bound : ∀ X q : ℝ, |X| ≤ 1 → |q| ≤ 1 →
      |(Y₂.eval (X, q)).1 - (1 - q + B₀ * X ^ 2)| ≤ (L₂ / 4) * d :=
    midAffine_eval_bound rfl hM1_pos hd_nn hM1_d hY1_q20 hp00_1 hp10_1 hp01_1 hp20_1
      hp11_1 hp02_1 hq11_1 hj hd0_abs hd1_abs hd2_abs hnj_diff hj_inv_diff
  have hY2c := quadField_eval_coeffs Y₂
  rcases hY2c with ⟨hc0_eq, hp10_eq, hp01_eq, hp20_eq, hp02_eq, hp11_eq⟩
  set c₀ := Y₂.p00
  set c₁ := -Y₂.p01
  set M₂ := (L₂ / 4) * d
  set e00 := (Y₂.eval (0, 0)).1 - (1 - (0 : ℝ) + B₀ * 0 ^ 2)
  set e01 := (Y₂.eval (0, 1)).1 - (1 - (1 : ℝ) + B₀ * 0 ^ 2)
  set e0m1 := (Y₂.eval (0, -1)).1 - (1 - (-1 : ℝ) + B₀ * 0 ^ 2)
  set e10 := (Y₂.eval (1, 0)).1 - (1 - (0 : ℝ) + B₀ * 1 ^ 2)
  set em10 := (Y₂.eval (-1, 0)).1 - (1 - (0 : ℝ) + B₀ * (-1 : ℝ) ^ 2)
  set e11 := (Y₂.eval (1, 1)).1 - (1 - (1 : ℝ) + B₀ * 1 ^ 2)
  have he00 : |e00| ≤ M₂ := hY2_eval_bound 0 0 (by norm_num) (by norm_num)
  have he01 : |e01| ≤ M₂ := hY2_eval_bound 0 1 (by norm_num) (by norm_num)
  have he0m1 : |e0m1| ≤ M₂ := hY2_eval_bound 0 (-1) (by norm_num) (by norm_num)
  have he10 : |e10| ≤ M₂ := hY2_eval_bound 1 0 (by norm_num) (by norm_num)
  have hem10 : |em10| ≤ M₂ := hY2_eval_bound (-1) 0 (by norm_num) (by norm_num)
  have he11 : |e11| ≤ M₂ := hY2_eval_bound 1 1 (by norm_num) (by norm_num)
  have hc0_diff : |c₀ - 1| ≤ M₂ := by
    have h : c₀ - 1 = e00 := by
      rw [hc0_eq]
      dsimp only [e00]
      ring
    rw [h]
    exact he00
  have hc1_diff : |c₁ - 1| ≤ M₂ := by
    rw [show c₁ - 1 = -(e01 - e0m1) / 2 by dsimp [e01, e0m1, c₁]; rw [hp01_eq]; ring]
    rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have ht := abs_sub e01 e0m1
    linarith only [ht, he01, he0m1]
  have hM2_le : M₂ ≤ 1 / 512 := by
    dsimp [M₂]
    linarith only [hL2_d]
  have hc0_lo : 1 / 2 ≤ c₀ := by linarith only [(abs_le.1 hc0_diff).1, hM2_le]
  have hc0_hi : c₀ ≤ 2 := by linarith only [(abs_le.1 hc0_diff).2, hM2_le]
  have hc0_pos : 0 < c₀ := by linarith only [hc0_lo]
  have hc1_lo : 1 / 2 ≤ c₁ := by linarith only [(abs_le.1 hc1_diff).1, hM2_le]
  have hc1_hi : c₁ ≤ 2 := by linarith only [(abs_le.1 hc1_diff).2, hM2_le]
  have hc1_ne : c₁ ≠ 0 := by linarith only [hc1_lo]
  have hY2_p02 : |Y₂.p02| ≤ (L₂ / 2) * d := by
    rw [show Y₂.p02 = (e01 + e0m1) / 2 - e00 by dsimp [e01, e0m1, e00]; rw [hp02_eq]; ring]
    have t1 := abs_sub ((e01 + e0m1) / 2) e00
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at t1
    have t2 := abs_add_le e01 e0m1
    have hM : 2 * M₂ = (L₂ / 2) * d := by dsimp [M₂]; ring
    linarith only [t1, t2, he01, he0m1, he00, hM]
  have hY2_p10 : |Y₂.p10| ≤ M₂ := by
    rw [show Y₂.p10 = (e10 - em10) / 2 by dsimp [e10, em10]; rw [hp10_eq]; ring]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have ht := abs_sub e10 em10
    linarith only [ht, he10, hem10]
  have hY2_p11 : |Y₂.p11| ≤ L₂ * d := by
    rw [show Y₂.p11 = e11 - e10 - e01 + e00 by dsimp [e11, e10, e01, e00]; rw [hp11_eq]; ring]
    have t1 := abs_add_le (e11 - e10 - e01) e00
    have t2 := abs_sub (e11 - e10) e01
    have t3 := abs_sub e11 e10
    have hM : 4 * M₂ = L₂ * d := by dsimp [M₂]; ring
    linarith only [t1, t2, t3, he11, he10, he01, he00, hM]
  have hY2_p20 : |Y₂.p20 - B₀| ≤ (L₂ / 2) * d := by
    rw [show Y₂.p20 - B₀ = (e10 + em10) / 2 - e00 by dsimp [e10, em10, e00]; rw [hp20_eq]; ring]
    have t1 := abs_sub ((e10 + em10) / 2) e00
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at t1
    have t2 := abs_add_le e10 em10
    have hM : 2 * M₂ = (L₂ / 2) * d := by dsimp [M₂]; ring
    linarith only [t1, t2, he10, hem10, he00, hM]
  have hY2_p20_exact : Y₂.p20 = Y₁.p20 / j := by
    rw [hp20_eq]
    have he10_v : (Y₂.eval (1, 0)).1 = j * (Y₁.eval ((1 - d₁) / j, -n / j)).1 + d₂ * d₀ := by
      rw [QuadField.pushforward_eval]
      have hs : (midAffine n j d₁ d₂ hj).symm (1, 0) = ((1 - d₁) / j, -n / j) := by
        change ((1 - d₁ - d₂ * 0) / j, 0 - n / j) = ((1 - d₁) / j, -n / j)
        ext <;> ring
      have hs2 : (Y₁.eval ((1 - d₁) / j, -n / j)).2 = d₀ := by
        have hq1 := hY2_q 1 0
        rw [QuadField.pushforward_eval, hs, one_smul] at hq1
        dsimp [midAffine] at hq1
        linarith only [hq1]
      rw [hs, one_smul]; dsimp [midAffine]; rw [hs2]
    have hem10_v : (Y₂.eval (-1, 0)).1 = j * (Y₁.eval ((-1 - d₁) / j, -n / j)).1 + d₂ * d₀ := by
      rw [QuadField.pushforward_eval]
      have hs : (midAffine n j d₁ d₂ hj).symm (-1, 0) = ((-1 - d₁) / j, -n / j) := by
        change ((-1 - d₁ - d₂ * 0) / j, 0 - n / j) = ((-1 - d₁) / j, -n / j)
        ext <;> ring
      have hs2 : (Y₁.eval ((-1 - d₁) / j, -n / j)).2 = d₀ := by
        have hq1 := hY2_q (-1) 0
        rw [QuadField.pushforward_eval, hs, one_smul] at hq1
        dsimp [midAffine] at hq1
        linarith only [hq1]
      rw [hs, one_smul]; dsimp [midAffine]; rw [hs2]
    have he00_v : (Y₂.eval (0, 0)).1 = j * (Y₁.eval (-d₁ / j, -n / j)).1 + d₂ * d₀ := by
      rw [QuadField.pushforward_eval]
      have hs : (midAffine n j d₁ d₂ hj).symm (0, 0) = (-d₁ / j, -n / j) := by
        change ((0 - d₁ - d₂ * 0) / j, 0 - n / j) = (-d₁ / j, -n / j)
        ext <;> ring
      have hs2 : (Y₁.eval (-d₁ / j, -n / j)).2 = d₀ := by
        have hq1 := hY2_q 0 0
        rw [QuadField.pushforward_eval, hs, one_smul] at hq1
        dsimp [midAffine] at hq1
        linarith only [hq1]
      rw [hs, one_smul]; dsimp [midAffine]; rw [hs2]
    rw [he10_v, hem10_v, he00_v]
    dsimp [QuadField.eval]
    field_simp [hj]
    ring
  have hY2_eval_form : ∀ X q : ℝ, Y₂.eval (X, q) =
      (c₀ - c₁ * q - (-Y₂.p02) * q ^ 2 + (Y₂.p10 + Y₂.p11 * q) * X + Y₂.p20 * X ^ 2,
       X * q + d₀) := by
    intro X q
    have hq_eq := hY2_q X q
    ext
    · dsimp [QuadField.eval, c₀, c₁]; ring
    · exact hq_eq
  set A : AffineEquiv ℝ (ℝ × ℝ) (ℝ × ℝ) :=
    (shearY v).trans ((midAffine n j d₁ d₂ hj).trans (scaleShiftAffine c₀ c₁ hc0_pos hc1_ne))
  have hpush : Y.pushforward A (Real.sqrt c₀)⁻¹ =
      chartField (2 * Y₂.p20 - 1) (c₀ * (-Y₂.p02) / c₁ ^ 2)
        (Y₂.p11 * Real.sqrt c₀ / c₁) (Y₂.p10 / Real.sqrt c₀)
        (c₁ * d₀ / (c₀ * Real.sqrt c₀)) := by
    dsimp [A]
    have hmul : (Real.sqrt c₀)⁻¹ = ((Real.sqrt c₀)⁻¹ * 1) * 1 := by ring
    rw [hmul, ← QuadField.pushforward_comp, ← QuadField.pushforward_comp]
    exact scaleShiftAffine_pushforward_chart hc0_pos hc1_ne hY2_eval_form
  have hc_20 : |Y.p20 - B₀| ≤ d := (abs_sub_X_B_le_norm B₀ Y).2.2.2.1
  have hbounds := chartNorm_scalar_bounds hKv_pos hM1_pos hL2_pos hM1_le_L2 hKv_le_M1 rfl
    hd_nn hv_abs hv_le1 hj_lo hj hc0_diff hc1_diff hc0_lo hc0_hi hc1_lo hc1_hi
    hd0_abs hd1_abs hd2_abs hnj_diff hnj_abs hj_inv_diff hq11_1 hq11_diff hp20_diff hc_20
    hY2_p02 hY2_p10 hY2_p11 hY2_p20 hY2_p20_exact
  have hA0 : A (0, 0) = ((d₁ + d₂ * (n / j)) / Real.sqrt c₀, c₁ * (n / j) / c₀ - 1) := by
    ext <;> simp [A, shearY, midAffine, scaleShiftAffine] <;> ring
  have hA1 : A.linear (1, 0) - (1, 0) = ((j + d₂ * v) / Real.sqrt c₀ - 1, c₁ * v / c₀) := by
    have hlin : A.linear (1, 0) =
        (scaleShiftAffine c₀ c₁ hc0_pos hc1_ne).linear
          ((midAffine n j d₁ d₂ hj).linear ((shearY v).linear (1, 0))) := rfl
    rw [hlin]
    ext <;> dsimp [shearY, midAffine, scaleShiftAffine] <;> ring
  have hA2 : A.linear (0, 1) - (0, 1) = (d₂ / Real.sqrt c₀, c₁ / c₀ - 1) := by
    have hlin : A.linear (0, 1) =
        (scaleShiftAffine c₀ c₁ hc0_pos hc1_ne).linear
          ((midAffine n j d₁ d₂ hj).linear ((shearY v).linear (0, 1))) := rfl
    rw [hlin]
    ext <;> dsimp [shearY, midAffine, scaleShiftAffine] <;> ring
  refine ⟨⟨2 * Y₂.p20 - 1, c₀ * (-Y₂.p02) / c₁ ^ 2, Y₂.p11 * Real.sqrt c₀ / c₁,
      Y₂.p10 / Real.sqrt c₀, c₁ * d₀ / (c₀ * Real.sqrt c₀), A, c₀, hc0_pos, hpush⟩, ?_⟩
  dsimp only
  rw [hA0, hA1, hA2]
  exact hbounds

end CrossZero
