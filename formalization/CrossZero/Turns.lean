module

public import CrossZero.Model

@[expose] public section

/-! The sign of q and regularity of upper turns, without a preassigned
return section or any assumption on the diameter of the orbit. -/

noncomputable section
open Filter Set Metric Topology
namespace CrossZero

variable {B k α b δ : ℝ} {Γ : Orbit} {γ : ℝ → Plane} {τ : ℝ}

lemma deriv_x {X : QuadField} (h : HasDerivAt γ (X.eval (γ τ)) τ) :
    HasDerivAt (fun t => (γ t).1) (X.eval (γ τ)).1 τ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt _ h

lemma deriv_q (h : HasDerivAt γ ((Y B k α b δ).eval (γ τ)) τ) :
    HasDerivAt (fun t => q (γ t)) ((γ τ).1 * q (γ τ) + δ) τ := by
  have h' := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt τ h
  rw [Y_eval] at h'
  exact h'.const_add 1

lemma IsPeriodicOrbit.nonempty {X : QuadField} (hΓ : IsPeriodicOrbit X Γ) :
    Γ.Nonempty := by
  obtain ⟨γ,_,_,_,_,rfl,_⟩ := hΓ
  exact range_nonempty γ

lemma IsPeriodicOrbit.preconnected {X : QuadField} (hΓ : IsPeriodicOrbit X Γ) :
    IsPreconnected Γ := by
  obtain ⟨γ,_,_,h,_,rfl,_⟩ := hΓ
  exact isPreconnected_range (continuous_iff_continuousAt.mpr fun t => (h t).continuousAt)

/-- At a maximum of either sign of q, the velocity in q vanishes. -/
theorem q_turn_eq {z : Plane} (hΓ : IsPeriodicOrbit (Y B k α b δ) Γ)
    (hz : z ∈ Γ) (hm : IsMaxOn q Γ z ∨ IsMinOn q Γ z) :
    z.1 * q z + δ = 0 := by
  obtain ⟨γ,T,hT,h,_,rfl,_⟩ := hΓ
  obtain ⟨t,rfl⟩ := hz
  rcases hm with hmax | hmin
  · have he : IsLocalMax (fun s => q (γ s)) t :=
      Eventually.of_forall fun s => hmax (mem_range_self s)
    exact he.hasDerivAt_eq_zero (deriv_q (h t))
  · have he : IsLocalMin (fun s => q (γ s)) t :=
      Eventually.of_forall fun s => hmin (mem_range_self s)
    exact he.hasDerivAt_eq_zero (deriv_q (h t))

/-- A closed solution hitting q=0 must have zero drift. -/
lemma drift_zero_of_q_zero {T : ℝ} (hT : 0 < T)
    (h : ∀ t, HasDerivAt γ ((Y B k α b δ).eval (γ t)) t)
    (hp : ∀ t, γ (t+T) = γ t) (hz : q (γ τ) = 0) : δ = 0 := by
  let x : ℝ → ℝ := fun s => (γ s).1
  have hc : Continuous x := continuous_iff_continuousAt.mpr fun t => (deriv_x (h t)).continuousAt
  let w : ℝ → ℝ := fun t => Real.exp (-(∫ s in τ..t, x s))
  have hd (t : ℝ) : HasDerivAt (fun s => w s * q (γ s)) (w t * δ) t := by
    have hw := (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable τ t)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).neg.exp
    refine (hw.mul (deriv_q (h t))).congr_deriv ?_
    simp only [w,x,Pi.neg_apply]
    ring
  have hf : Continuous (fun s => w s * q (γ s)) :=
    continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  obtain ⟨c,_,hzero⟩ := exists_hasDerivAt_eq_zero (f' := fun t => w t * δ)
    (show τ < τ+T by linarith) hf.continuousOn (by simp [hp,hz]) (fun t _ => hd t)
  exact (mul_eq_zero.mp hzero).resolve_left (Real.exp_ne_zero _)

/-- No nonconstant periodic orbit of (1.2) can meet the line q=0. -/
theorem q_ne_zero (hΓ : IsPeriodicOrbit (Y B k α b δ) Γ) {z : Plane} (hz : z ∈ Γ) :
    q z ≠ 0 := by
  obtain ⟨m,hm,hmax⟩ := (periodicOrbit_isCompact hΓ).exists_isMaxOn hΓ.nonempty
    continuous_fst.continuousOn
  have hne := periodicOrbit_eval_ne_zero hΓ m hm
  obtain ⟨γ,T,hT,h,hp,rfl,_⟩ := hΓ
  obtain ⟨τ,rfl⟩ := hz
  obtain ⟨s,rfl⟩ := hm
  intro heq
  have hd := drift_zero_of_q_zero hT h hp heq
  subst δ
  have hxmax : IsLocalMax (fun t => (γ t).1) s :=
    Eventually.of_forall fun t => hmax (mem_range_self t)
  have hx0 := hxmax.hasDerivAt_eq_zero (deriv_x (h s))
  have hq0 : q (γ s) = 0 := by
    have hc : Continuous (fun t => (γ t).1) :=
      continuous_iff_continuousAt.mpr fun t => (deriv_x (h t)).continuousAt
    have hq : Continuous (fun t => q (γ t)) :=
      continuous_iff_continuousAt.mpr fun t => (deriv_q (h t)).continuousAt
    have hrel (u v : ℝ) (huv : u ≤ v) :
        q (γ v) = Real.exp (∫ t in u..v, (γ t).1) * q (γ u) := by
      simpa using ode_integrating_factor (b := fun _ => 0) huv hc.continuousOn continuousOn_const
        hq.continuousOn (fun t _ => (deriv_q (h t)).hasDerivWithinAt) v (right_mem_Icc.mpr huv)
    rcases le_total τ s with ht|ht
    · simp [hrel τ s ht, heq]
    · have he := hrel s τ ht
      rw [heq] at he
      exact (mul_eq_zero.mp he.symm).resolve_left (Real.exp_ne_zero _)
  exact hne (Prod.ext hx0 (by simp [hq0]))

/-- The orbit lies in a single open half-plane. -/
theorem q_sign (hΓ : IsPeriodicOrbit (Y B k α b δ) Γ) :
    (∀ z ∈ Γ, 0 < q z) ∨ (∀ z ∈ Γ, q z < 0) := by
  by_contra! hn
  obtain ⟨⟨x,hx,hx'⟩,y,hy,hy'⟩ := hn
  obtain ⟨z,hz,hz'⟩ := hΓ.preconnected.intermediate_value hx hy continuous_q.continuousOn
    (show (0 : ℝ) ∈ Icc (q x) (q y) from ⟨hx',hy'⟩)
  exact q_ne_zero hΓ hz hz'

/-- The second derivative test, proved with one-sided slopes. -/
lemma second_nonpos {f g : ℝ → ℝ} {a u : ℝ}
    (h : ∀ t, HasDerivAt f (g t) t) (hg : HasDerivAt g u a)
    (hm : ∀ t, f t ≤ f a) : u ≤ 0 := by
  have gm : g a = 0 := (show IsLocalMax f a from Eventually.of_forall hm).hasDerivAt_eq_zero (h a)
  by_contra! hup
  have hs := (hasDerivAt_iff_tendsto_slope_left_right.mp hg).2.eventually (lt_mem_nhds hup)
  obtain ⟨b,hab,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hs
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun t => (h t).continuousAt
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f g hab hc.continuousOn (fun t _ => h t)
  have hpos : 0 < slope g a t := hsub ht
  rw [slope_def_field, gm, sub_zero, he] at hpos
  exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hm b)) (sub_nonneg.mpr (le_of_lt hab)))
    (sub_nonneg.mpr ht.1.le))) hpos

/-- At a maximum of |q|, both the sign of the horizontal velocity and
the location on the graph x = −δ/q follow from the ODE. -/
theorem regular_abs_turn {z : Plane} (hΓ : IsPeriodicOrbit (Y B k α b δ) Γ)
    (hz : z ∈ Γ) (hm : ∀ w ∈ Γ, |q w| ≤ |q z|) :
    z.1 * q z + δ = 0 ∧ ((Y B k α b δ).eval z).1 < 0 := by
  have hz0 := q_ne_zero hΓ hz
  have hn := periodicOrbit_eval_ne_zero hΓ z hz
  obtain ⟨γ,_,_,h,_,rfl,_⟩ := hΓ
  obtain ⟨t,rfl⟩ := hz
  let Q := fun t => q (γ t)
  let x := fun t => (γ t).1
  let V := fun t => x t * Q t + δ
  let g := fun t => 2 * Q t * V t
  have hd (s : ℝ) : HasDerivAt (fun u => Q u ^ 2) (g s) s := by
    have e : HasDerivAt Q (V s) s := deriv_q (h s)
    simp only [sq]
    exact (e.mul e).congr_deriv (by unfold g; ring)
  have hmax (s : ℝ) : Q s ^ 2 ≤ Q t ^ 2 := sq_le_sq.mpr (hm _ (mem_range_self s))
  have hm' : IsLocalMax (fun u => Q u ^ 2) t := Eventually.of_forall hmax
  have hv : V t = 0 := (mul_eq_zero.mp (hm'.hasDerivAt_eq_zero (hd t))).resolve_left
    (mul_ne_zero (by norm_num) hz0)
  have hQ : HasDerivAt Q 0 t := hv ▸ (show HasDerivAt Q (V t) t from deriv_q (h t))
  have hg : HasDerivAt g (2 * Q t ^ 2 * ((Y B k α b δ).eval (γ t)).1) t := by
    have hV := ((deriv_x (h t)).mul hQ).add_const δ
    refine ((hQ.const_mul 2).mul hV).congr_deriv ?_
    ring
  have he := second_nonpos hd hg hmax
  have hnonpos := nonpos_of_mul_nonpos_right he
    (show 0 < 2 * Q t ^ 2 from mul_pos (by norm_num) (sq_pos_of_ne_zero hz0))
  refine ⟨hv,lt_of_le_of_ne hnonpos ?_⟩
  intro hzero
  apply hn
  apply Prod.ext hzero
  rw [Y_eval]
  exact hv

def upperTurn (δ Q : ℝ) : Plane := (-δ / Q, Q - 1)
@[simp] lemma q_upperTurn (δ Q : ℝ) : q (upperTurn δ Q) = Q := by
  simp only [q,upperTurn]
  ring

theorem eq_upperTurn {z : Plane} (hΓ : IsPeriodicOrbit (Y B k α b δ) Γ)
    (hz : z ∈ Γ) (hm : IsMaxOn q Γ z) : z = upperTurn δ (q z) := by
  apply Prod.ext
  · exact (eq_div_iff (q_ne_zero hΓ hz)).mpr (eq_neg_of_add_eq_zero_left (q_turn_eq hΓ hz (.inl hm)))
  · simp [upperTurn,q]

/-- Two periodic images of the same field are identical as soon as they
meet. This uses uniqueness of solutions, not an ordering convention. -/
theorem orbit_eq_of_mem {X : QuadField} {Γ' : Orbit} {z : Plane}
    (h : IsPeriodicOrbit X Γ) (h' : IsPeriodicOrbit X Γ') (hz : z ∈ Γ) (hz' : z ∈ Γ') :
    Γ = Γ' := by
  obtain ⟨γ,_,he,hγ⟩ := exists_isMinimalPeriodParam h z hz
  obtain ⟨γ',_,he',hγ'⟩ := exists_isMinimalPeriodParam h' z hz'
  have eq : γ = γ' := funext (quadField_ode_unique_univ hγ.2.1 hγ'.2.1 (he.trans he'.symm))
  rw [hγ.2.2.2.1,hγ'.2.2.2.1,eq]

theorem max_height_injective {Γ' : Orbit} {z z' : Plane}
    (h : IsPeriodicOrbit (Y B k α b δ) Γ) (h' : IsPeriodicOrbit (Y B k α b δ) Γ')
    (hz : z ∈ Γ) (hz' : z' ∈ Γ') (hm : IsMaxOn q Γ z) (hm' : IsMaxOn q Γ' z')
    (he : q z = q z') : Γ = Γ' := by
  have e : z = z' := (eq_upperTurn h hz hm).trans (by rw [he, ← eq_upperTurn h' hz' hm'])
  exact orbit_eq_of_mem h h' hz (e.symm ▸ hz')

end CrossZero
