module

public import CrossZero.Height

@[expose] public section

/-!
A coercive comparison on the original orbit, replacing the compact-time
limiting-orbit argument of Lemma 5. For u=q>0 the test function
W=v²/2+u/2+2/u has derivative v times a function which at parameter zero
is 1-u/2-2/u ≤ -1. On any fixed level of W this sign is uniform.
-/

noncomputable section
open Set Filter Topology
namespace CrossZero

def barrier (u w : ℝ) := w^2/2 + u/2 + 2/u

namespace Params

def W (p : Params) (z : Plane) := barrier (q z) (v p.δ z)

def rate (p : Params) (u w : ℝ) :=
  p.B*w^2 + damping p.B p.α p.b p.δ u * w + p.Gq u + u/2 - 2/u

lemma W_deriv {p : Params} {γ : ℝ → Plane} {t : ℝ}
    (hd : HasDerivAt γ (p.field.eval (γ t)) t) (hq : 0 < q (γ t)) :
    HasDerivAt (fun s => p.W (γ s))
      (v p.δ (γ t) * p.rate (q (γ t)) (v p.δ (γ t))) t := by
  have hv := deriv_v hd hq.ne'
  have hu := deriv_qv hd hq.ne'
  have h := (((hv.mul hv).div_const 2).add (hu.div_const 2)).add
    ((hasDerivAt_const t (2 : ℝ)).div hu hq.ne')
  simp only [W,barrier,sq]
  refine h.congr_deriv ?_
  simp only [rate,Gq]
  field_simp
  ring

lemma rate_zero {u : ℝ} (hu : 0 < u) (w : ℝ) : (0:Params).rate u w < 0 := by
  simp only [rate,B,k,α,b,δ,Gq,G,damping,Prod.fst_zero,Prod.snd_zero]
  ring_nf
  field_simp
  nlinarith [sq_nonneg (u-2)]

lemma sublevel {C u w : ℝ} (hC : 2 ≤ C) (hu : 0 < u) (hw : barrier u w ≤ C) :
    (u,w) ∈ Icc (1/C) (2*C) ×ˢ Icc (-C) C := by
  have hCp : 0 < C := by linarith
  unfold barrier at hw
  have hh : 0 < 2/u := by positivity
  have hl : (2:ℝ)/u ≤ C := by nlinarith [sq_nonneg w]
  have h2 : w^2 ≤ C^2 := by nlinarith
  refine ⟨⟨?_,?_⟩,abs_le.mp (abs_le_of_sq_le_sq h2 hCp.le)⟩
  · rw [div_le_iff₀ hCp]
    linarith [(div_le_iff₀ hu).mp hl]
  · nlinarith [sq_nonneg w]

lemma continuousAt_rate (p : Params) (x : Plane) (hu : 0 < x.1) :
    ContinuousAt (fun z : Params × Plane => z.1.rate z.2.1 z.2.2) (p,x) := by
  unfold rate damping Gq G B k α b δ
  fun_prop (disch := simp [hu.ne'])

lemma near_rate (x : Plane) (hu : 0 < x.1) :
    ∀ᶠ z : Params × Plane in 𝓝 ((0:Params),x), z.1.rate z.2.1 z.2.2 < 0 := by
  have hc := continuousAt_rate 0 x hu
  have hr : (0:Params).rate x.1 x.2 < 0 := rate_zero hu x.2
  exact hc.eventually_lt continuousAt_const hr

/-- For a fixed barrier level there is one neighbourhood of coefficients.
No compactness of the family of trajectories is assumed. -/
theorem eventually_rate {C : ℝ} (hC : 2 ≤ C) :
    ∀ᶠ p : Params in 𝓝 0, ∀ z : Plane, 0 < q z → p.W z ≤ C →
      p.rate (q z) (v p.δ z) < 0 := by
  let K := Icc (1/C) (2*C) ×ˢ Icc (-C) C
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hev : ∀ᶠ p : Params in 𝓝 0, ∀ x ∈ K, p.rate x.1 x.2 < 0 := by
    apply hK.eventually_forall_of_forall_eventually
      (P := fun (p : Params) x => p.rate x.1 x.2 < 0)
    intro x hx
    have hl : 1 / C ≤ x.1 := hx.1.1
    have hu : 0 < x.1 := (one_div_pos.mpr (by linarith : 0 < C)).trans_le hl
    exact near_rate x hu
  filter_upwards [hev] with p hp z hz hw
  have hmem : (q z, v p.δ z) ∈ K := sublevel (w := v p.δ z) hC hz hw
  exact hp (q z, v p.δ z) hmem

private theorem barrier_left {a b C : ℝ} {f g : ℝ → ℝ}
    (hd : ∀ t, HasDerivAt f (g t) t) (ha : C < f a)
    (hsg : ∀ t ∈ Ioo a b, f t = C → 0 < g t) (t : ℝ) (ht : t ∈ Icc a b) : C ≤ f t := by
  by_contra! hlt
  have hat := ht.1.lt_of_ne (by intro h; rw [h] at ha; exact ha.not_ge hlt.le)
  obtain ⟨r,hr,he,hg⟩ := Chords.descending hd hat ha hlt
  exact hg.not_gt (hsg r ⟨hr.1,hr.2.trans_le ht.2⟩ he)

private theorem barrier_right {a b C : ℝ} {f g : ℝ → ℝ}
    (hd : ∀ t, HasDerivAt f (g t) t) (hb : C < f b)
    (hsg : ∀ t ∈ Ioo a b, f t = C → g t < 0) (t : ℝ) (ht : t ∈ Icc a b) : C ≤ f t := by
  by_contra! hlt
  have htb := ht.2.lt_of_ne (by intro h; rw [h] at hlt; exact hb.not_ge hlt.le)
  obtain ⟨r,hr,he,hg⟩ := Chords.descending (f := fun t => -f t) (g := fun t => -g t)
    (fun t => (hd t).neg) htb (neg_lt_neg hlt) (neg_lt_neg hb)
  exact (neg_nonpos.mp hg).not_gt (hsg r ⟨ht.1.trans_lt hr.1,hr.2⟩ (neg_inj.mp he))

theorem high_barrier {C : ℝ} (hC : 2 ≤ C) :
    ∀ᶠ p : Params in 𝓝 0, ∀ Γ : Orbit, IsPeriodicOrbit p.field Γ →
      (∃ z ∈ Γ, 2*C < q z) → ∀ z ∈ Γ, 0 < q z ∧ C ≤ p.W z := by
  filter_upwards [eventually_rate hC] with p hp Γ hΓ hh
  obtain ⟨z,hz,hz'⟩ := hh
  have hpos := (q_sign hΓ).resolve_right fun hn => (hn z hz).not_ge (by linarith)
  obtain ⟨w,hw,hmax⟩ := (periodicOrbit_isCompact hΓ).exists_isMaxOn hΓ.nonempty
    continuous_q.continuousOn
  obtain ⟨γ,T,he,hγ⟩ := exists_isMinimalPeriodParam hΓ w hw
  subst w
  obtain ⟨m,hm,_,hneg,hplus,_,_⟩ := two_arcs hγ hpos hmax
  have hr (t : ℝ) : γ t ∈ Γ := hγ.2.2.2.1.symm ▸ mem_range_self t
  have hq (t : ℝ) := hpos _ (hr t)
  have hu : C < p.W (γ 0) := by
    unfold W barrier
    have htop : 2*C < q (γ 0) := hz'.trans_le (hmax hz)
    linarith only [htop,sq_nonneg (v p.δ (γ 0)),div_pos (by norm_num : (0:ℝ)<2) (hq 0)]
  have hu' : C < p.W (γ T) := by simpa using
    (show C < p.W (γ (0+T)) from (hγ.2.2.1 0).symm ▸ hu)
  let f := fun t => p.W (γ t)
  let g := fun t => v p.δ (γ t) * p.rate (q (γ t)) (v p.δ (γ t))
  have hd (t) : HasDerivAt f (g t) t := W_deriv (hγ.2.1 t) (hq t)
  have hv (t) : v p.δ (γ t) = speed p.δ (γ t) / q (γ t) := by
    have hqn := hq t
    unfold v speed
    field_simp
  have hleft (t) (ht : t ∈ Ioo 0 m) (he : f t = C) : 0 < g t := by
    have hvt : v p.δ (γ t) < 0 := by rw [hv]; exact div_neg_of_neg_of_pos (hneg t ht) (hq t)
    exact mul_pos_of_neg_of_neg hvt (hp _ (hq t) he.le)
  have hright (t) (ht : t ∈ Ioo m T) (he : f t = C) : g t < 0 := by
    have hvt : 0 < v p.δ (γ t) := by rw [hv]; exact div_pos (hplus t ht) (hq t)
    exact mul_neg_of_pos_of_neg hvt (hp _ (hq t) he.le)
  intro y hy
  refine ⟨hpos y hy,?_⟩
  rw [hγ.2.2.2.1] at hy
  obtain ⟨r,rfl⟩ := hy
  have hper : Function.Periodic γ T := hγ.2.2.1
  obtain ⟨t,ht,het⟩ := hper.exists_mem_Ico hγ.1 r 0
  rw [zero_add] at ht
  rw [het]
  rcases le_total t m with htm|htm
  · exact barrier_left hd hu hleft t ⟨ht.1,htm⟩
  · exact barrier_right hd hu' hright t ⟨htm,ht.2.le⟩

/-- In a fixed positive height window, both the signed velocity and x
diverge on high orbits. We keep the direction needed for each arc. -/
theorem escape {R : ℝ} (hR : 1 ≤ R) :
    ∀ᶠ p : Params in 𝓝 0, ∀ Γ : Orbit, IsPeriodicOrbit p.field Γ →
      (∃ z ∈ Γ, 16*R^2 < q z) →
      (∀ z ∈ Γ, 0 < q z) ∧ (∃ z ∈ Γ, q z < 1/R) ∧
      ∀ z ∈ Γ, q z ∈ Icc (1/R) R →
        (speed p.δ z < 0 ∧ z.1 < -R) ∨ (0 < speed p.δ z ∧ R < z.1) := by
  have hR0 : 0 < R := by linarith
  have hR2 : R ≤ R^2 := by nlinarith
  have hC : 2 ≤ 8*R^2 := by linarith
  filter_upwards [high_barrier hC,eventually_revG,eventually_small] with p hbar hg hs Γ hΓ hh
  have h := hbar Γ hΓ (by simpa only [show 2 * (8*R^2) = 16*R^2 by ring] using hh)
  have hpos (z) (hz : z ∈ Γ) := (h z hz).1
  have hinv (u : ℝ) (hu : 1/R ≤ u) : 1/u ≤ R := by
    rw [div_le_iff₀ ((one_div_pos.mpr hR0).trans_le hu)]
    rw [mul_comm]
    exact (div_le_iff₀ hR0).mp hu
  refine ⟨hpos,?_,?_⟩
  · obtain ⟨w,hw,hmin⟩ := (periodicOrbit_isCompact hΓ).exists_isMinOn hΓ.nonempty
      continuous_q.continuousOn
    have hu := low_min hg hΓ hpos hw hmin
    have hq := hpos w hw
    have hv : v p.δ w = 0 := by
      have he := q_turn_eq hΓ hw (.inr hmin)
      unfold v
      field_simp
      linarith
    refine ⟨w,hw,?_⟩
    by_contra! hge
    have hw' := (h w hw).2
    unfold W barrier at hw'
    rw [hv,show 2 / q w = 2 * (1 / q w) by ring] at hw'
    linarith [hinv _ hge]
  · intro z hz hu
    have hq := hpos z hz
    have hδ : |p.δ/q z| ≤ R := by
      rw [abs_div,abs_of_pos hq]
      exact (div_le_div_of_nonneg_right (show |p.δ| ≤ 1 by linarith [hs.2.2.2.2]) hq.le).trans
        (hinv _ hu.1)
    have hv : 2*R < |v p.δ z| := by
      by_contra! hle
      have hsquare := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hle
      rw [sq_abs] at hsquare
      have hz' := (h z hz).2
      unfold W barrier at hz'
      rw [show 2 / q z = 2 * (1 / q z) by ring] at hz'
      linarith [hinv _ hu.1,hu.2]
    have he : speed p.δ z = v p.δ z * q z := by
      unfold speed v
      field_simp
    rw [he]
    rcases lt_abs.mp hv with h1|h1
    · right
      exact ⟨mul_pos (by linarith) hq,by unfold v at h1; linarith [(abs_le.mp hδ).2]⟩
    · left
      exact ⟨mul_neg_of_neg_of_pos (by linarith) hq,by unfold v at h1; linarith [(abs_le.mp hδ).1]⟩

end Params
end CrossZero
