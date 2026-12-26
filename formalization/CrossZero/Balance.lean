module

public import CrossZero.Turns

@[expose] public section

/-! An alternative to the strip divergence argument in Lemma 5.
The damping coefficient in (2.11) must vanish somewhere on any
nonconstant periodic orbit, also when q is negative. -/

noncomputable section
open Set Filter Topology
namespace CrossZero

def v (δ : ℝ) (z : Plane) : ℝ := z.1 + δ / q z

def damping (B α b δ u : ℝ) : ℝ := b + α*u - (1 + 2*B)*δ/u

def G (B k α b δ u : ℝ) : ℝ :=
  1 - α*δ - u - k*u^2 - b*δ/u + B*δ^2/u^2

def weight (B u : ℝ) : ℝ := Real.exp (-2*B * Real.log u)

def force (B k α b δ u : ℝ) : ℝ := weight B u * G B k α b δ u / u

def energy (B k α b δ a : ℝ) (z : Plane) : ℝ :=
  weight B (q z) * v δ z ^ 2 / 2 - ∫ u in a..q z, force B k α b δ u

variable {B k α b δ a : ℝ} {Γ : Orbit} {γ : ℝ → Plane} {τ : ℝ}

lemma weight_pos (B u : ℝ) : 0 < weight B u := Real.exp_pos _

lemma deriv_qv (h : HasDerivAt γ ((Y B k α b δ).eval (γ τ)) τ) (hn : q (γ τ) ≠ 0) :
    HasDerivAt (fun t => q (γ t)) (q (γ τ) * v δ (γ τ)) τ := by
  refine (deriv_q h).congr_deriv ?_
  unfold v
  field_simp

theorem deriv_v (h : HasDerivAt γ ((Y B k α b δ).eval (γ τ)) τ) (hn : q (γ τ) ≠ 0) :
    HasDerivAt (fun t => v δ (γ t))
      (B * v δ (γ τ)^2 + damping B α b δ (q (γ τ)) * v δ (γ τ) +
        G B k α b δ (q (γ τ))) τ := by
  have hd := (deriv_x h).add ((hasDerivAt_const τ δ).div (deriv_q h) hn)
  refine hd.congr_deriv ?_
  rw [Y_eval]
  simp only [v,damping,G]
  field_simp
  ring

lemma deriv_weight (h : HasDerivAt γ ((Y B k α b δ).eval (γ τ)) τ) (hn : q (γ τ) ≠ 0) :
    HasDerivAt (fun t => weight B (q (γ t)))
      (weight B (q (γ τ)) * (-2*B*v δ (γ τ))) τ := by
  refine (((((deriv_qv h hn).log hn).const_mul (-2*B))).exp).congr_deriv ?_
  rw [mul_div_cancel_left₀ _ hn]
  rfl

lemma force_continuous (B k α b δ : ℝ) :
    ContinuousOn (force B k α b δ) {x : ℝ | x ≠ 0} := by
  intro u hu
  change u ≠ 0 at hu
  apply ContinuousAt.continuousWithinAt
  unfold force weight G
  fun_prop (disch := simp [hu])

/-- No term from the variation of parameters enters this derivative.
All five coefficients are held fixed along the solution. -/
theorem deriv_energy (h : HasDerivAt γ ((Y B k α b δ).eval (γ τ)) τ)
    (ha : ∀ u ∈ uIcc a (q (γ τ)), u ≠ 0) :
    HasDerivAt (fun t => energy B k α b δ a (γ t))
      (weight B (q (γ τ)) * v δ (γ τ)^2 * damping B α b δ (q (γ τ))) τ := by
  have hn := ha _ right_mem_uIcc
  have hF := force_continuous B k α b δ
  have hopen : IsOpen {x : ℝ | x ≠ 0} := isOpen_ne_fun continuous_id continuous_const
  have hI := intervalIntegral.integral_hasDerivAt_right
    ((hF.mono (show uIcc a (q (γ τ)) ⊆ {x | x ≠ 0} from fun _ => ha _)).intervalIntegrable)
    (hF.stronglyMeasurableAtFilter hopen _ hn) (hF.continuousAt (hopen.mem_nhds hn))
  have hv := deriv_v h hn
  have hk := ((deriv_weight h hn).mul (hv.mul hv)).div_const 2
  have hp := hI.comp τ (deriv_qv h hn)
  simp only [energy, sq]
  refine (hk.sub hp).congr_deriv ?_
  simp only [force,Pi.mul_apply]
  field_simp
  ring

private lemma monotone_periodic_constant {f : ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hp : Function.Periodic f T) (hm : Monotone f) (x y : ℝ) : f x = f y := by
  obtain ⟨z,hz,he⟩ := hp.exists_mem_Ico hT x y
  rw [he]
  exact le_antisymm ((hm hz.2.le).trans_eq (hp y)) (hm hz.1)

/-- A sign-definite derivative of a periodic quantity vanishes identically. -/
lemma periodic_deriv_zero {f g : ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hp : Function.Periodic f T) (hd : ∀ t, HasDerivAt f (g t) t)
    (hs : (∀ t, 0 ≤ g t) ∨ (∀ t, g t ≤ 0)) (t : ℝ) : g t = 0 := by
  have he : ∀ s, f s = f t := by
    rcases hs with h|h
    · exact fun s => monotone_periodic_constant hT hp (monotone_of_hasDerivAt_nonneg hd h) s t
    · have hm := antitone_of_hasDerivAt_nonpos hd h
      have hp' : Function.Periodic (fun s => -f s) T := by intro s; simp only [hp s]
      intro s
      exact neg_injective (monotone_periodic_constant hT hp' (fun _ _ hst => neg_le_neg (hm hst)) s t)
  exact (hd t).unique ((hasDerivAt_const t (f t)).congr_of_eventuallyEq (Eventually.of_forall he))

theorem damping_zero (hΓ : IsPeriodicOrbit (Y B k α b δ) Γ) :
    ∃ z ∈ Γ, damping B α b δ (q z) = 0 := by
  have hne (z : Plane) (hz : z ∈ Γ) := q_ne_zero hΓ hz
  have hc := (hΓ.preconnected.image q continuous_q.continuousOn).ordConnected
  obtain ⟨γ,T,hT,h,hp,rfl,⟨t,ht⟩⟩ := hΓ
  let d := fun t => damping B α b δ (q (γ t))
  have hq (t) := hne _ (mem_range_self t)
  have hd : Continuous d := by
    have hγ : Continuous γ := continuous_iff_continuousAt.mpr fun t => (h t).continuousAt
    unfold d damping
    fun_prop (disch := exact hq)
  by_contra! hn
  have hs : (∀ t, 0 ≤ d t) ∨ (∀ t, d t ≤ 0) := by
    by_contra! hn'
    obtain ⟨⟨i,hi⟩,j,hj⟩ := hn'
    obtain ⟨s,hs⟩ := intermediate_value_univ i j hd (show (0:ℝ) ∈ Icc (d i) (d j) from ⟨hi.le,hj.le⟩)
    exact hn _ (mem_range_self s) hs
  let f := fun s => energy B k α b δ (q (γ 0)) (γ s)
  let g := fun s => weight B (q (γ s)) * v δ (γ s)^2 * d s
  have hfd (s : ℝ) : HasDerivAt f (g s) s := by
    apply deriv_energy (h s)
    intro u hu
    obtain ⟨z,hz,rfl⟩ := hc.uIcc_subset (mem_image_of_mem q (mem_range_self 0))
      (mem_image_of_mem q (mem_range_self s)) hu
    exact hne z hz
  have hsg : (∀ t, 0 ≤ g t) ∨ (∀ t, g t ≤ 0) :=
    hs.imp (fun h t => mul_nonneg (mul_nonneg (weight_pos _ _).le (sq_nonneg _)) (h t))
      (fun h t => mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (weight_pos _ _).le (sq_nonneg _)) (h t))
  have hv (s : ℝ) : v δ (γ s) = 0 := by
    have hps : Function.Periodic f T := by intro u; dsimp [f]; rw [hp]
    have hzero := periodic_deriv_zero hT hps hfd hsg s
    have h1 := (mul_eq_zero.mp hzero).resolve_right (hn _ (mem_range_self s))
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h1).resolve_left (weight_pos _ _).ne')
  have hconst : q (γ t) = q (γ 0) :=
    is_const_of_deriv_eq_zero (f := fun s => q (γ s))
      (fun s => (deriv_q (h s)).differentiableAt)
      (fun s => by rw [(deriv_qv (h s) (hq s)).deriv,hv,mul_zero]) _ _
  apply ht
  have h1 := hv t
  have h2 := hv 0
  unfold v at h1 h2
  rw [hconst] at h1
  exact Prod.ext (by linarith) (add_left_cancel hconst)

end CrossZero
