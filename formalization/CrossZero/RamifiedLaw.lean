module

public import CrossZero.RamifiedUnit

@[expose] public section

/-! Parameter-dependent saddle transit for every positive saddle
ratio. A fixed ramification makes the coefficient C⁸. -/
noncomputable section
open Set Filter Topology Real
open scoped ContDiff unitInterval
namespace CrossZero.Ramified
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {p : P}
    {r : State P → ℝ} {J : ℕ} {O : State P → Prop}

lemma Transit.passage (c : Transit p) (hO : ∀ᶠ z in 𝓝 (origin p), O z) :
    ∀ᶠ U in 𝓝[>] (0:ℝ), ContDiffAt ℝ 8 (c.coeff U) (origin p) ∧
    ∀ᶠ z in 𝓝 (origin p), 0 < z.2.1 → 0 < z.2.2 →
      Flight c.rate O z.1 z.2 (U,z.2.2*z.2.1^(c.expo z.1)*c.coeff U z) := by
  have h₁ : Tendsto (fun U : ℝ => (p,U)) (𝓝[>] 0) (𝓝 (p,0)) :=
    tendsto_const_nhds.prodMk_nhds nhdsWithin_le_nhds
  have h₂ : Tendsto (fun U : ℝ => (start p,U)) (𝓝[>] 0) (𝓝 (start p,0)) :=
    tendsto_const_nhds.prodMk_nhds nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,h₁.eventually (c.Hc.eventually (by norm_num)),
    h₂.eventually (eventually_eventually_nhds.mpr (c.path_good (c.good.and hO)))] with U hu hh hg
  have hU : 0 < U := hu
  have ht : Tendsto (c.data U) (𝓝 (origin p)) (𝓝 (start p)) := by
    rw [← c.data0 U];exact (c.data_c U).continuousAt
  have hr : ContinuousAt (fun z : State P => z.2.1) (origin p) := continuousAt_snd.fst
  refine ⟨c.coeff_c hU hh,?_⟩
  filter_upwards [ht.eventually c.ode,(ht.prodMk_nhds tendsto_const_nhds).eventually hg,
    hr.eventually (gt_mem_nhds hU)] with z ho he hz hx hy
  have hj : (c.data U z).j ∈ Ioo (0:ℝ) 1 := ⟨div_pos hx hU,(div_lt_one hU).mpr hz⟩
  have hw : 0 < (c.data U z).W := mul_pos hy (exp_pos _)
  obtain ⟨y,h0,hy',hd⟩ := ho
  have h := c.follow hj hx hw hd (he hj hx (div_mul_cancel₀ _ hU.ne').symm y hy')
  rw [(c.endpoints hx hU h0 hy').1,(c.endpoints hx hU h0 hy').2] at h
  exact h

def Law (r : State P → ℝ) (O : State P → Prop) (J : ℕ) (p : P) (U : ℝ)
    (C : State P → ℝ) : Prop :=
  ContDiffAt ℝ 8 C (origin p) ∧ (∀ z, 0 < C z) ∧
  ∀ᶠ z in 𝓝 (origin p), 0 < z.2.1 → 0 < z.2.2 →
    Flight r O z.1 (z.2.1^J,z.2.2) (U^J,z.2.2*z.2.1^((J:ℝ)*r (origin z.1))*C z)

lemma raise_c {n : ℕ∞ω} (J : ℕ) : ContDiff ℝ n (raise (P := P) J) := by
  unfold raise;fun_prop

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
lemma raise_zero (hJ : 0 < J) (p : P) : raise J (origin p) = origin p := by
  simp [raise,origin,hJ.ne']

lemma raise_tends (hJ : 0 < J) :
    Tendsto (raise J) (𝓝 (origin p)) (𝓝 (origin p)) := by
  simpa only [raise_zero hJ] using (raise_c (n := 1) J).continuous.tendsto (origin p)

theorem law [FiniteDimensional ℝ P] [CompleteSpace P]
    (hr : ContDiffAt ℝ 11 r (origin p)) (hj : 0 < J) (hn : 30 < (J:ℝ)*r (origin p))
    (hO : ∀ᶠ z in 𝓝 (origin p), O z) :
    ∀ᶠ U in 𝓝[>] (0:ℝ), ∃ C, Law r O J p U C := by
  have hg : ContDiffAt ℝ 11 (accelerate J r) (origin p) := by
    unfold accelerate
    have hs : ContDiffAt ℝ 11 r (raise J (origin p)) := by rwa [raise_zero hj]
    exact contDiffAt_const.mul (hs.comp _ (f := raise J) (raise_c J).contDiffAt)
  have he : 30 < accelerate J r (origin p) := by rwa [accelerate,raise_zero hj]
  obtain ⟨b,hb⟩ := form hg he
  obtain ⟨c,hc⟩ := transit b
  have hq : c.rate = accelerate J r := hc ▸ hb
  have hp := c.passage (O := O ∘ raise J) ((raise_tends hj).eventually hO)
  filter_upwards [hp,self_mem_nhdsWithin] with U h hu
  refine ⟨c.coeff U,h.1,c.coeff_pos hu,?_⟩
  filter_upwards [h.2] with z hz ht hw
  have hh := hz ht hw
  rw [Form.expo,hq,show accelerate J r (origin z.1) = (J:ℝ)*r (origin z.1) by
    rw [accelerate,raise_zero hj]] at hh
  exact hh.raise hj

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem choose_power (hp : 0 < r (origin p)) :
    ∀ᶠ J : ℕ in atTop, 0 < J ∧ 30 < (J:ℝ)*r (origin p) := by
  filter_upwards [eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (30/r (origin p)))] with J hj hh
  exact ⟨hj,(div_lt_iff₀ hp).mp hh⟩

end CrossZero.Ramified
