module

public import CrossZero.TwoArcs
public import CrossZero.Capture
public import CrossZero.Reuse.PeriodicGlue

@[expose] public section

/-! The time order of a periodic orbit in the original quadratic field. -/

noncomputable section
open Set Filter Topology
namespace CrossZero

def speed (δ : ℝ) (z : Plane) := z.1 * q z + δ

@[fun_prop] lemma continuous_speed (δ : ℝ) : Continuous (speed δ) := by
  unfold speed
  fun_prop

variable {B k α b δ T : ℝ} {Γ : Orbit} {γ : ℝ → Plane} {z z' : Plane}

/-- Height and its time derivative separate points away from q=0. -/
lemma eq_of_q_speed (hn : q z ≠ 0) (he : q z = q z') (hv : speed δ z = speed δ z') :
    z = z' := by
  unfold speed at hv
  rw [← he] at hv
  exact Prod.ext (mul_right_cancel₀ hn (add_right_cancel hv)) (add_left_cancel he)

lemma speed_deriv_at_turn {τ : ℝ}
    (hd : HasDerivAt γ ((Y B k α b δ).eval (γ τ)) τ) (hz : speed δ (γ τ) = 0) :
    HasDerivAt (fun t => speed δ (γ t))
      (((Y B k α b δ).eval (γ τ)).1 * q (γ τ)) τ := by
  refine (((deriv_x hd).mul (deriv_q hd)).add_const δ).congr_deriv ?_
  change _ + _ * speed δ (γ τ) = _
  rw [hz,mul_zero,add_zero]

lemma speed_simple_at_turn
    (hΓ : IsPeriodicOrbit (Y B k α b δ) Γ) (hz : z ∈ Γ) (hs : speed δ z = 0) :
    ((Y B k α b δ).eval z).1 * q z ≠ 0 := by
  refine mul_ne_zero (fun he => periodicOrbit_eval_ne_zero hΓ _ hz (Prod.ext he ?_))
    (q_ne_zero hΓ hz)
  rw [Y_eval]
  exact hs

/-- Every nonconstant periodic orbit in the positive half-plane has just
one upper and one lower turn per minimal period. No smallness is needed. -/
theorem two_arcs (hγ : IsMinimalPeriodParam (Y B k α b δ) Γ γ T)
    (hp : ∀ z ∈ Γ, 0 < q z) (hm : IsMaxOn q Γ (γ 0)) :
    ∃ m ∈ Ioo 0 T, speed δ (γ m) = 0 ∧
      (∀ t ∈ Ioo 0 m, speed δ (γ t) < 0) ∧ (∀ t ∈ Ioo m T, 0 < speed δ (γ t)) ∧
      StrictAntiOn (fun t => q (γ t)) (Icc 0 m) ∧
      StrictMonoOn (fun t => q (γ t)) (Icc m T) := by
  have hΓ := isPeriodicOrbit_of_isMinimalPeriodParam hγ
  have hT := hγ.1
  have hd := hγ.2.1
  have hper := hγ.2.2.1
  have hr (t : ℝ) : γ t ∈ Γ := hγ.2.2.2.1.symm ▸ mem_range_self t
  have h0 : speed δ (γ 0) = 0 := q_turn_eq hΓ (hr _) (.inl hm)
  have hh (w) (hw : w ∈ Γ) : |q w| ≤ |q (γ 0)| := by
    rw [abs_of_pos (hp w hw),abs_of_pos (hp _ (hr 0))]
    exact hm hw
  have hn := (regular_abs_turn hΓ (hr _) hh).2
  have hneg := mul_neg_of_neg_of_pos hn (hp _ (hr 0))
  have heT : γ T = γ 0 := by simpa using hper 0
  have hT0 : speed δ (γ T) = 0 := by rwa [heT]
  have hnegt : ((Y B k α b δ).eval (γ T)).1 * q (γ T) < 0 := by rwa [heT]
  have hcont : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  refine Chords.split (f := fun t => q (γ t)) (g := fun t => speed δ (γ t))
    (fun t => deriv_q (hd t)) ((continuous_speed _).comp hcont) hT (congrArg q heT)
    ?_ ?_ ?_ ?_ ?_
  · intro t ht
    refine (hm (hr t)).lt_of_ne ?_
    intro eq
    have hmt : IsMaxOn q Γ (γ t) := fun w hw => (hm hw).trans_eq eq.symm
    have hs : speed δ (γ t) = 0 := q_turn_eq hΓ (hr _) (.inl hmt)
    have he := eq_of_q_speed (hp _ (hr t)).ne' eq (hs.trans h0.symm)
    exact ht.1.ne' (minimalPeriod_injOn hγ ⟨ht.1.le,ht.2⟩ ⟨le_rfl,hT⟩ he)
  · intro t u ht htu hu eq he
    have he' := eq_of_q_speed (hp _ (hr t)).ne' eq he
    exact htu.ne (minimalPeriod_injOn hγ ⟨ht.le,htu.trans hu⟩ ⟨(ht.trans htu).le,hu⟩ he')
  · simpa only [h0] using (Chords.signs_of_deriv_neg (speed_deriv_at_turn (hd 0) h0) hneg).2
  · simpa only [hT0] using (Chords.signs_of_deriv_neg (speed_deriv_at_turn (hd T) hT0) hnegt).1
  · intro t _ hs
    exact ⟨_,speed_simple_at_turn hΓ (hr t) hs,speed_deriv_at_turn (hd t) hs⟩

/-- A turn at a minimal height in the positive half-plane always points
to the right. -/
theorem lower_turn_regular (hΓ : IsPeriodicOrbit (Y B k α b δ) Γ)
    (hz : z ∈ Γ) (hp : 0 < q z) (hm : IsMinOn q Γ z) :
    0 < ((Y B k α b δ).eval z).1 := by
  obtain ⟨γ,T,he,hγ⟩ := exists_isMinimalPeriodParam hΓ z hz
  subst z
  have hd := hγ.2.1
  have hs : speed δ (γ 0) = 0 := q_turn_eq hΓ hz (.inr hm)
  have hneg := second_nonpos (f := fun s => -q (γ s)) (g := fun s => -speed δ (γ s))
    (fun s => (deriv_q (hd s)).neg) (speed_deriv_at_turn (hd 0) hs).neg
    (fun s => neg_le_neg (hm (by rw [hγ.2.2.2.1]; exact mem_range_self s)))
  have hlt := lt_of_le_of_ne (neg_nonpos.mp hneg) (speed_simple_at_turn hΓ hz hs).symm
  exact pos_of_mul_pos_left hlt hp.le

end CrossZero
