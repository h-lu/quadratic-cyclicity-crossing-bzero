module

public import CrossZero.Separable

@[expose] public section

/-! The two center loci of §2.3. Equality of the two arrivals is
verified on the genuine hit domain. No analyticity assumption enters
the exclusion of isolated cycles. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.Params
variable {p : Params} {Q : ℝ}

def reflect (z : Plane) : Plane := (-z.1,z.2)

theorem reversible_identity (ha : p.α = 0) (hb : p.b = 0) (hδ : p.δ = 0)
    (h : p.passes Q) : p.FL Q = p.FR Q := by
  obtain ⟨⟨ht,hw,γ,hd,hz,he,hn⟩,hr⟩ := h.hits
  have hd' : Segment ((-1:ℝ) • p.field) (reflect ∘ γ) (p.shot 1 Q).1 := by
    intro t ht'
    have hv := hd t ht'
    have hx := (deriv_x hv).neg
    have hy := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hv
    refine (hx.prodMk hy).congr_deriv ?_
    rw [QuadField.eval_smul,field,Y_eval,Y_eval]
    simp [reflect,q,hδ,ha,hb]
  have hz' : (reflect ∘ γ) 0 = upperTurn p.δ Q := by simp [hz,reflect,upperTurn,hδ]
  have he' : (reflect ∘ γ) (p.shot 1 Q).1 = (0,p.FL Q-1) := by simp [he,reflect]
  have hf : FirstHit ((-1:ℝ) • p.field) (upperTurn p.δ Q) Bottom (p.shot 1 Q).1
      (0,p.FL Q-1) := by
    refine ⟨ht,hw,_,hd',hz',he',?_⟩
    intro t ht' h'
    exact hn t ht' ⟨neg_eq_zero.mp h'.1,h'.2⟩
  exact sub_left_inj.mp (congrArg Prod.snd (hf.unique hr).2)

def phaseDefect (p : Params) := |p.b + p.α*q₀ p.k| + |p.α| * |p.B-Bstar p.k|

theorem phaseDefect_zero_iff :
    p.phaseDefect = 0 ↔ p.b = -p.α*q₀ p.k ∧ (p.α = 0 ∨ p.B = Bstar p.k) := by
  rw [phaseDefect,add_eq_zero_iff_of_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) (abs_nonneg _)),
    mul_eq_zero,abs_eq_zero,abs_eq_zero,abs_eq_zero,sub_eq_zero,add_eq_zero_iff_eq_neg,neg_mul]

theorem center_identity (hk : 0 < 1+4*p.k) (hδ : p.δ = 0) (hp : p.phaseDefect = 0)
    (ho : p.openTurn Q) (hf : p.f Q = 0) : p.FL =ᶠ[𝓝 Q] p.FR := by
  obtain ⟨hb,ha|hB⟩ := phaseDefect_zero_iff.mp hp
  · exact ho.eventually.mono fun _ ht => reversible_identity ha (by simp [hb,ha]) hδ ht.passes
  exact separable_identity hk hB hb hδ ho hf

/-- When the linear drift and the mixed term vanish, the constant
translation in the other equation must vanish on any closed orbit. -/
theorem drift_eq_zero {Γ : Orbit} (h : IsPeriodicOrbit p.field Γ)
    (hB : 1+2*p.B ≠ 0) (ha : p.α = 0) (hb : p.b = 0) : p.δ = 0 := by
  obtain ⟨z,hz,he⟩ := damping_zero h
  simp only [damping,ha,hb,zero_mul,add_zero,zero_sub,neg_eq_zero,div_eq_zero_iff,
    mul_eq_zero,or_iff_right hB,or_iff_left (q_ne_zero h hz)] at he
  exact he

theorem high_center :
    ∀ᶠ p : Params in 𝓝 0, p.δ = 0 → p.phaseDefect = 0 →
      ∀ Q : ℝ, 64 < Q → p.root Q → ¬ IsolatedZero p.f Q := by
  filter_upwards [eventually_small,high_open] with p hs ho hδ hp Q hQ hr
  have hk : 0 < 1+4*p.k := by linarith [(abs_le.mp hs.2.1).1]
  exact not_isolated_of_eventually_zero
    ((center_identity hk hδ hp (ho Q hQ hr) hr.2.2).mono fun _ e => sub_eq_zero.mpr e)

theorem center_count :
    ∀ᶠ p : Params in 𝓝 0, p.δ = 0 → p.phaseDefect = 0 → N p.field H (captureRadius 64) = 0 := by
  filter_upwards [high_center,tube_le_high (M := 64) le_rfl] with p hc ht hδ hp
  apply nonpos_iff_eq_zero.mp
  apply ht.trans
  rw [isolatedMass_le_iff]
  intro s hs
  have he : s = ∅ := Finset.eq_empty_of_forall_notMem fun Q hQ =>
    hc hδ hp Q (hs Q hQ).1 (hs Q hQ).2.1 (hs Q hQ).2.2
  simp [he]

end CrossZero.Params
