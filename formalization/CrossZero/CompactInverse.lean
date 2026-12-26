module

public import CrossZero.StrongProjection

@[expose] public section

/-! A common smooth inverse near a compact set on which the map is
injective and its derivative nonsingular. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
namespace CrossZero.Fiber

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {K : Set E} {F G : E → E} {x : E} {n : ℕ}

structure InverseAt (F G : E → E) (n : ℕ) (x : E) : Prop where
  smooth : ContDiffAt ℝ n G (F x)
  left : ∀ᶠ y in 𝓝 x, G (F y) = y
  right : ∀ᶠ y in 𝓝 (F x), F (G y) = y

theorem inverse_at (hc : ContDiffAt ℝ (n+1:ℕ) F x)
    (hi : ∀ v, fderiv ℝ F x v = 0 → v = 0) :
    ∃ G, InverseAt F G (n+1) x := by
  let L := (fderiv ℝ F x).toLinearMap
  have hj : Function.Injective L := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr hi)
  let e := (LinearEquiv.ofBijective L ⟨hj,LinearMap.injective_iff_surjective.mp hj⟩).toContinuousLinearEquiv
  have hn : ((n+1:ℕ) : ℕ∞ω) ≠ 0 := by simp
  have hd : HasFDerivAt F (e : E →L[ℝ] E) x := (hc.differentiableAt hn).hasFDerivAt
  have hs := hc.hasStrictFDerivAt hd hn
  exact ⟨hc.localInverse hd hn,hc.to_localInverse hd hn,hs.eventually_left_inverse,
    hs.eventually_right_inverse⟩

omit [FiniteDimensional ℝ E] in
lemma InverseAt.agree (h : InverseAt F G n x) {H : E → E}
    (hl : ∀ᶠ y in 𝓝 x, H (F y) = y) : InverseAt F H n x := by
  have ht : Tendsto G (𝓝 (F x)) (𝓝 x) := by
    simpa [h.left.self_of_nhds] using h.smooth.continuousAt.tendsto
  have he : H =ᶠ[𝓝 (F x)] G := by
    filter_upwards [h.right,ht.eventually hl] with y hy hh
    rwa [hy] at hh
  refine ⟨h.smooth.congr_of_eventuallyEq he,hl,?_⟩
  filter_upwards [h.right,he] with y hy hh
  rwa [hh]

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
lemma local_separation (hc : ∀ x ∈ K, ContinuousAt F x) (hi : InjOn F K)
    (hl : ∀ x ∈ K, ∃ G : E → E, ∀ᶠ y in 𝓝 x, G (F y) = y) {x y : E}
    (hx : x ∈ K) (hy : y ∈ K) :
    ∀ᶠ q : E × E in 𝓝 (x,y), F q.1 = F q.2 → q.1 = q.2 := by
  by_cases he : x = y
  · subst y
    obtain ⟨G,hG⟩ := hl x hx
    filter_upwards [continuousAt_fst.eventually hG,continuousAt_snd.eventually hG]
      with q ha hb h
    exact ha.symm.trans ((congrArg G h).trans hb)
  have hh : F x ≠ F y := fun h => he (hi hx hy h)
  have hg : ContinuousAt (fun q : E × E => F q.1 - F q.2) (x,y) :=
    ((hc _ hx).comp (x := (x,y)) (f := Prod.fst) continuousAt_fst).sub
      ((hc _ hy).comp (x := (x,y)) (f := Prod.snd) continuousAt_snd)
  exact (hg.eventually_ne (sub_ne_zero.mpr hh)).mono fun _ h e =>
    False.elim (h (sub_eq_zero.mpr e))

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
lemma common_left (hk : IsCompact K) (hc : ∀ x ∈ K, ContinuousAt F x) (hi : InjOn F K)
    (hl : ∀ x ∈ K, ∃ G : E → E, ∀ᶠ y in 𝓝 x, G (F y) = y) :
    ∃ G : E → E, ∀ x ∈ K, ∀ᶠ y in 𝓝 x, G (F y) = y := by
  have hh : ∀ᶠ d : E × E in 𝓝 0, ∀ q ∈ K ×ˢ K,
      F (q.1+d.1) = F (q.2+d.2) → q.1+d.1 = q.2+d.2 := by
    apply (hk.prod hk).eventually_forall_of_forall_eventually
    intro q hq
    have ht : Tendsto (fun p : (E × E) × E × E => p.2+p.1) (𝓝 (0,q)) (𝓝 q) := by
      simpa using (show ContinuousAt (fun p : (E × E) × E × E => p.2+p.1) (0,q) by
        fun_prop).tendsto
    exact ht.eventually (local_separation hc hi hl hq.1 hq.2)
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp hh
  let U := {z | ∃ x ∈ K, dist z x < r}
  have hinj : InjOn F U := by
    rintro u ⟨x,hx,hux⟩ v ⟨y,hy,hvy⟩ huv
    have hd : dist (u-x,v-y) 0 < r := by
      rwa [dist_zero_right,Prod.norm_def,← dist_eq_norm,← dist_eq_norm,max_lt_iff,
        and_iff_right hux]
    have he := h hd (x,y) ⟨hx,hy⟩
    simpa [add_sub_cancel,huv] using he
  refine ⟨Function.invFunOn F U,fun x hx => ?_⟩
  filter_upwards [ball_mem_nhds x hr] with y hy
  exact hinj.leftInvOn_invFunOn (show y ∈ U from ⟨x,hx,hy⟩)

theorem compact_inverse (hk : IsCompact K) (hi : InjOn F K)
    (hc : ∀ x ∈ K, ContDiffAt ℝ (n+1:ℕ) F x)
    (hd : ∀ x ∈ K, ∀ v, fderiv ℝ F x v = 0 → v = 0) :
    ∃ G, ∀ x ∈ K, InverseAt F G (n+1) x := by
  have he (x) (hx : x ∈ K) := inverse_at (hc x hx) (hd x hx)
  obtain ⟨G,hG⟩ := common_left hk (fun x hx => (hc x hx).continuousAt) hi (by
    intro x hx
    obtain ⟨g,hg⟩ := he x hx
    exact ⟨g,hg.left⟩)
  refine ⟨G,fun x hx => ?_⟩
  obtain ⟨g,hg⟩ := he x hx
  exact hg.agree (hG _ hx)

end CrossZero.Fiber
