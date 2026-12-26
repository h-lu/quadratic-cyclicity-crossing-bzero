module

public import CrossZero.SaddlePoint

@[expose] public section

/-! Transferring the scalar slope equation back to a moving origin. -/
noncomputable section
open Set Filter Topology
open scoped unitInterval ContDiff
namespace CrossZero.Saddle

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    {n : ℕ} {p : P}

def lastD (g : P × ℝ → ℝ) (x : P × ℝ) := deriv (fun t => g (x.1,t)) x.2

omit [CompleteSpace P] in
lemma lastD_smooth {g : P × ℝ → ℝ} {x : P × ℝ}
    (hg : ContDiffAt ℝ (n+1 : ℕ) g x) : ContDiffAt ℝ n (lastD g) x := by
  have hd : ContDiffAt ℝ n (fun y => fderiv ℝ g y (0,1)) x :=
    (hg.fderiv_right (by simp)).clm_apply contDiffAt_const
  apply hd.congr_of_eventuallyEq
  filter_upwards [hg.eventually (by simp)] with y hy
  exact ((hy.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt y.2
    ((hasDerivAt_const _ y.1).prodMk (hasDerivAt_id' _))).deriv

omit [CompleteSpace P] in
lemma lastD_eq {g : P × ℝ → ℝ} {x : P × ℝ}
    (hg : ContDiffAt ℝ (n+1 : ℕ) g x) :
    HasDerivAt (fun t => g (x.1,t)) (lastD g x) x.2 :=
  partial_last (by omega : 1 ≤ n+1) hg

/-- The new coordinates are u = x − x₀ and z = y − y₀,
with U,V giving the original velocities divided by u at z = m u. -/
theorem moving_graph (hn : 1 ≤ n) {U V : P × ℝ × ℝ → ℝ}
    {X Y : P → ℝ → ℝ → ℝ} {x y : P → ℝ} {s a : ℝ}
    (hx : ContDiffAt ℝ n x p) (hy : ContDiffAt ℝ n y p)
    (ha : 0 ≤ a)
    (hu : ContDiffAt ℝ n U (p,0,s)) (hv : ContDiffAt ℝ n V (p,0,s))
    (hne : U (p,0,s) ≠ 0) (he : V (p,0,s) = s * U (p,0,s))
    (hd : HasDerivAt (fun m => V (p,0,m) / U (p,0,m)) (-a) s)
    (heq : ∀ᶠ r in 𝓝 p, ∀ u m : ℝ, X r (x r+u) (y r+u*m) = u * U (r,u,m) ∧
        Y r (x r+u) (y r+u*m) = u * V (r,u,m)) :
    ∃ g : P × ℝ → ℝ, (∀ r, g (r,x r) = y r) ∧ lastD g (p,x p) = s ∧
      ContDiffAt ℝ n g (p,x p) ∧
      (∀ᶠ z in 𝓝 (p,x p), (∀ w, V (z.1,w,s) = s * U (z.1,w,s)) →
        g z = y z.1 + (z.2 - x z.1) * s) ∧
      ∀ᶠ z in 𝓝 (p,x p), lastD g z * X z.1 z.2 (g z) = Y z.1 z.2 (g z) := by
  obtain ⟨m, hm, hc, hz, h⟩ := invariant_slope hn ha hu hv hne he hd
  let τ : P × ℝ → P × ℝ := fun z => (z.1,z.2 - x z.1)
  have ht : ContDiffAt ℝ n τ (p,x p) :=
    contDiffAt_fst.prodMk (contDiffAt_snd.sub (hx.comp _ contDiffAt_fst))
  have et : τ (p,x p) = (p,0) := by simp [τ]
  have ht' : Tendsto τ (𝓝 (p,x p)) (𝓝 (p,0)) := by rw [← et]; exact ht.continuousAt
  let g : P × ℝ → ℝ := fun z => y z.1 + (z.2-x z.1)*m (τ z)
  have hD : ∀ᶠ z in 𝓝 (p,x p), lastD g z =
      deriv (fun u => u * m (z.1,u)) (z.2 - x z.1) ∧
      lastD g z = m (τ z)+(τ z).2*lastD m (τ z) := by
    filter_upwards [ht'.eventually (hc.eventually (by simp))] with z h'
    have ha' := (hasDerivAt_id' (τ z).2).mul (partial_last hn h')
    have hb : HasDerivAt (fun v => g (z.1,v))
        (m (τ z)+(τ z).2*lastD m (τ z)) z.2 := by
      have hd' := (ha'.comp z.2 (show HasDerivAt (fun v => v-x z.1) 1 z.2 from
        (hasDerivAt_id' z.2).sub_const _)).const_add (y z.1)
      simpa [lastD,τ,g,Function.comp_def] using! hd'
    refine ⟨hb.deriv.trans ?_,hb.deriv⟩
    simpa [lastD,τ] using! ha'.deriv.symm
  refine ⟨g,fun r => by simp [g],by rw [hD.self_of_nhds.2,et,hm]; simp,?_,?_,?_⟩
  · have hcm : ContDiffAt ℝ n (m ∘ τ) (p,x p) := by
      rw [← et] at hc
      exact hc.comp _ ht
    exact (hy.comp _ contDiffAt_fst).add ((contDiffAt_snd.sub
      (hx.comp _ contDiffAt_fst)).mul hcm)
  · filter_upwards [ht'.eventually hz] with z hz' he'
    exact congrArg (fun t => y z.1 + (z.2-x z.1)*t) (hz' fun t => he' _)
  · filter_upwards [hD,ht'.eventually h,continuousAt_fst.eventually heq] with z hd' h' hz'
    have he' := hz' (z.2-x z.1) (m (τ z))
    rw [add_sub_cancel] at he'
    change lastD g z * X z.1 z.2 (y z.1+(z.2-x z.1)*m (τ z)) = _
    rw [hd'.1,he'.1,show g z = _ from rfl,he'.2,mul_left_comm]
    exact congrArg ((z.2-x z.1)*·) h'

end CrossZero.Saddle
