module

public import CrossZero.StopEstimate

@[expose] public section

/-! Along any family of allowed passages, a limiting zero anywhere
beyond the foot forces divergence. This includes a zero at the foot
itself and does not distinguish multiplicities. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.Horizontal
variable {n : ℕ} {K : Set BasePoint} {c a z C η ε : ℝ}
  {p : Settings} {b : Chart K n}

lemma choose_eta (ha : 0 < a) (hC : 0 < C) (M : ℝ) :
    ∃ η ∈ Ioc (0:ℝ) 1, M ≤ -logWeight a C * Real.log η := by
  have h : 0 < logWeight a C := by unfold logWeight;positivity
  refine ⟨Real.exp (-(|M|+1)/logWeight a C),⟨Real.exp_pos _,Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (by linarith [abs_nonneg M]) h.le)⟩,?_⟩
  rw [Real.log_exp,neg_mul,mul_div_cancel₀ _ h.ne']
  linarith [le_abs_self M]

def stopConstant (p : Settings) (a : ℝ) := 2*a+2+|p.b|

lemma Chart.stop_bound (b : Chart K n) (c : ℝ) (ha : 0 < a) (hm : 0 ≤ p.m)
    (hz : quadratic p a = 0) (hη : 0 < η) :
    ∀ᶠ x : ℝ × Settings in 𝓝 (0,p), ∀ t ∈ Icc (a+η) (a+1),
      b.test c (x.1,x.2,t) ≤ stopConstant p a*(t-a) := by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro t ht
  have h₁ : 0 < t-a := by linarith [ht.1]
  have h₂ : 0 < t := by linarith
  have h₃ : t+a-p.b < stopConstant p a := by
    unfold stopConstant
    linarith [ht.2,neg_le_abs p.b]
  have hq : quadratic p t < stopConstant p a*(t-a) := by
    have he : quadratic p t = (t+a-p.b)*(t-a) := by
      unfold quadratic at hz ⊢
      linear_combination hz
    rw [he]
    exact mul_lt_mul_of_pos_right h₃ h₁
  have hg : ContinuousAt (fun x : (ℝ × Settings) × ℝ => (x.1.1,x.1.2,x.2)) ((0,p),t) :=
    by fun_prop
  have hc := (b.test_smooth c 0 (add_pos_of_nonneg_of_pos hm h₂).ne').continuousAt.comp
    (f := fun x : (ℝ × Settings) × ℝ => (x.1.1,x.1.2,x.2)) hg
  have hd : ContinuousAt (fun x : (ℝ × Settings) × ℝ => stopConstant p a*(x.2-a)) ((0,p),t) :=
    by fun_prop
  exact (hc.eventually_lt hd (by simpa using hq)).mono fun _ h => h.le

theorem Chart.cost_diverges {α : Type*} {F : Filter α} {r Z : α → ℝ} {q : α → Settings}
    (ha : 0 < a) (hza : z ≤ a) (hm : 0 ≤ p.m) (hz : quadratic p a = 0)
    (hr : Tendsto r F (𝓝 0)) (hq : Tendsto q F (𝓝 p)) (hZ : Tendsto Z F (𝓝 z))
    (hs : ∀ᶠ i in F, 0 < r i ∧ 0 < Z i ∧ Strip b c ((q i).stretch (r i)) 1 ε ∧
      allowed b c ((q i).stretch (r i)) (r i*Z i) 1) :
    Tendsto (fun i => (c*r i)^2 * b.cost c ((q i).stretch (r i)) (r i*Z i) 1) F atTop := by
  apply tendsto_atTop.2
  intro M
  have hC : 0 < stopConstant p a := by unfold stopConstant;positivity
  obtain ⟨η,hη,h⟩ := choose_eta ha hC M
  have h₀ := b.stop_bound c ha hm hz hη.1
  filter_upwards [hs,(hr.prodMk_nhds hq).eventually h₀,
    hZ.eventually (gt_mem_nhds (hza.trans_lt (lt_add_of_pos_right _ hη.1))),
    (hr.mul_const (a+1)).eventually (gt_mem_nhds (by simp : 0*(a+1) < 1))]
    with i hi hu ht hv
  obtain ⟨hi',hz',s,hh⟩ := hi
  exact h.trans (s.log_barrier hi' (mul_pos hi' hz') hh ha hC hη
    (mul_le_mul_of_nonneg_left ht.le hi'.le) hv.le hu)

end CrossZero.Horizontal
