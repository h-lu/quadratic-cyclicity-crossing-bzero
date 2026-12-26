module

public import CrossZero.OneSided

@[expose] public section

/-! There is no low equilibrium in the filling of a periodic orbit.
Together with the upper sign test this controls all possible stops
in the region between two closed trajectories. -/

noncomputable section
open Set Filter Topology
namespace CrossZero.Params

variable {p : Params} {Γ : Orbit} {z : Plane}

lemma small_box_velocity :
    ∀ᶠ p : Params in 𝓝 0, ∀ z : Plane, |z.1| ≤ 4 → q z ∈ Icc 0 (1/2) →
      0 < (p.field.eval z).1 := by
  let K : Set Plane := Icc (-4) 4 ×ˢ Icc (-1) (-(1/2))
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have he : ∀ᶠ p : Params in 𝓝 0, ∀ z ∈ K, 0 < (p.field.eval z).1 := by
    apply hK.eventually_forall_of_forall_eventually
    intro z hz
    have hc := (continuousAt_quadField_eval_comp
      (field_continuous.continuousAt.comp continuousAt_fst)
      (continuousAt_snd (p := ((0:Params),z)))).fst
    have hh : 0 < ((0:Params).field.eval z).1 := by
      rw [field_zero,X_B_eval]
      simp
      linarith [hz.2.2]
    exact continuousAt_const.eventually_lt hc hh
  filter_upwards [he] with p hp z hx hq
  exact hp _ ⟨abs_le.mp hx,by unfold q at hq; constructor <;> linarith [hq.1,hq.2]⟩

def angleTest (p : Params) (v h c : ℝ) :=
  1 + c - c*(2*p.B+(p.b+p.α*h)*v) + c^2*h*((1+2*p.k*h)*v^2-p.α*v)

lemma normal_eq_test (p : Params) (z : Plane) (hx : z.1 ≠ 0) (c : ℝ) :
    p.normalSlope z (c*q z/z.1) = q z * p.angleTest z.1⁻¹ (q z) c := by
  unfold normalSlope angleTest
  field_simp
  ring

lemma low_real_direction :
    ∀ᶠ p : Params in 𝓝 0, ∀ z : Plane, 4 < |z.1| → q z ∈ Ioc 0 (1/2) →
      ∃ r ≠ 0, p.normalSlope z r = 0 := by
  let K : Set Plane := Icc (-(1/4)) (1/4) ×ˢ Icc 0 (1/2)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have he : ∀ᶠ p : Params in 𝓝 0, ∀ a ∈ K, p.angleTest a.1 a.2 (-2) < 0 := by
    apply hK.eventually_forall_of_forall_eventually
    intro a ha
    have hc : Continuous (fun z : Params × Plane => z.1.angleTest z.2.1 z.2.2 (-2)) := by
      unfold angleTest B b α k
      fun_prop
    have hs : a.1^2 ≤ (1/4:ℝ)^2 := by nlinarith [ha.1.1,ha.1.2]
    have hh : (0:Params).angleTest a.1 a.2 (-2) < 0 := by
      norm_num [angleTest,B,b,α,k]
      nlinarith [mul_le_mul_of_nonneg_left hs ha.2.1,ha.2.2]
    exact (hc.continuousAt (x := ((0:Params),a))).eventually_lt continuousAt_const hh
  filter_upwards [he] with p hp z hx hq
  have hx' : z.1 ≠ 0 := abs_pos.mp (by linarith)
  have hv : |z.1⁻¹| ≤ 1/4 := by
    rw [abs_inv,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hx.le
  have hl : p.angleTest z.1⁻¹ (q z) (-2) < 0 :=
    hp (z.1⁻¹,q z) ⟨abs_le.mp hv,hq.1.le,hq.2⟩
  have hr : p.angleTest z.1⁻¹ (q z) 0 = 1 := by simp [angleTest]
  have hc : Continuous (p.angleTest z.1⁻¹ (q z)) := by unfold angleTest; fun_prop
  obtain ⟨c,_,heq⟩ := intermediate_value_Icc (show (-2:ℝ) ≤ 0 by norm_num)
    hc.continuousOn (show (0:ℝ) ∈ Icc _ _ from ⟨hl.le,hr.symm ▸ zero_le_one⟩)
  have hc' : c ≠ 0 := by intro e; rw [e,hr] at heq; exact one_ne_zero heq
  exact ⟨c*q z/z.1,div_ne_zero (mul_ne_zero hc' hq.1.ne') hx',
    by rw [normal_eq_test p z hx',heq,mul_zero]⟩

theorem no_low_eq :
    ∀ᶠ p : Params in 𝓝 0, ∀ Γ : Orbit, IsPeriodicOrbit p.field Γ →
      ∀ z ∈ filling Γ, q z ∈ Ioc 0 (1/2) → p.field.eval z ≠ 0 := by
  filter_upwards [small_box_velocity,low_real_direction] with p hs hd Γ hΓ z hz hq he
  have hx : 4 < |z.1| := by
    by_contra! h
    have h' := hs z h ⟨hq.1.le,hq.2⟩
    rw [he] at h'
    exact lt_irrefl _ h'
  obtain ⟨r,hr,he'⟩ := hd z hx hq
  exact no_real_line hΓ hz he hr he'

end CrossZero.Params
