module

public import CrossZero.PowerCorrection

@[expose] public section

/-! First variation at a fixed nonzero B. The scale a varies all three perturbing
coefficients together. No return, and no time, is held fixed. -/
noncomputable section
open Set Filter Topology Real
namespace CrossZero.Power

variable {S : Data} {Q σ α b δ : ℝ}

def land (S : Data) (Q σ α b δ a : ℝ) := (perturb S α b δ a).arrival σ Q
def duration (S : Data) (Q σ α b δ a : ℝ) := ((perturb S α b δ a).shot σ Q).1
def flight (S : Data) (σ α b δ a : ℝ) := σ • (perturb S α b δ a).field
def start (Q δ a : ℝ) := upperTurn (a*δ) Q
def finish (S : Data) (Q σ α b δ a : ℝ) : Plane := (0,land S Q σ α b δ a - 1)

@[simp] theorem land_zero (S : Data) (Q σ α b δ : ℝ) :
    land S Q σ α b δ 0 = (ref S).arrival σ Q := by simp [land]
@[simp] theorem start_zero (Q δ : ℝ) : start Q δ 0 = upperTurn 0 Q := by simp [start]
@[simp] theorem flight_zero (S : Data) (σ α b δ : ℝ) :
    flight S σ α b δ 0 = σ • (ref S).field := by simp [flight]
@[simp] theorem duration_zero (S : Data) (Q σ α b δ : ℝ) :
    duration S Q σ α b δ 0 = ((ref S).shot σ Q).1 := by simp [duration]

lemma moving_hit (hQ : Band S Q) (hσ : σ ≠ 0) (α b δ : ℝ) :
    ContDiffAt ℝ (⊤ : ℕ∞) (land S Q σ α b δ) 0 ∧
    ContinuousAt (duration S Q σ α b δ) 0 ∧
    ∀ᶠ a in 𝓝 (0:ℝ), FirstHit (flight S σ α b δ a) (start Q δ a) Bottom
      (duration S Q σ α b δ a) (finish S Q σ α b δ a) := by
  let v : ℝ → Params × ℝ := fun a => (perturb S α b δ a,Q)
  have hv : ContDiffAt ℝ (⊤ : ℕ∞) v 0 := (perturb_smooth S α b δ).contDiffAt.prodMk contDiffAt_const
  have hh : (v 0).1.transShot σ (v 0).2 := by
    simp only [v,perturb_zero]
    exact ref_transShot hQ hσ
  have h₁ := hh.arrival_smooth.comp (f := v) 0 hv
  have h₂ := hh.smooth.1.fst.comp (f := v) 0 hv
  refine ⟨h₁,h₂.continuousAt,?_⟩
  exact hv.continuousAt.eventually (hh.smooth.2.mono fun _ h => h.hits)

set_option maxHeartbeats 900000 in
theorem first_change (hQ : Band S Q) (hσ : σ^2 = 1) (α b δ : ℝ) :
    HasDerivAt (fun a => correction S Q σ α b δ a (finish S Q σ α b δ a) -
      correction S Q σ α b δ a (start Q δ a)) 0 0 := by
  have hσ' : σ ≠ 0 := by intro h; rw [h] at hσ; norm_num at hσ
  obtain ⟨_,hT,hh⟩ := moving_hit hQ hσ' α b δ
  obtain ⟨ht,_,γ,hd,hz,_,hn⟩ := hh.self_of_nhds
  have hX : ContinuousAt (flight S σ α b δ) 0 :=
    ((continuous_const (y := σ)).smul (Params.field_continuous.comp
      (perturb_smooth S α b δ).continuous)).continuousAt
  have hc : ContinuousAt (start Q δ) 0 := by
    unfold start upperTurn
    fun_prop (disch := exact hQ.pos.ne')
  refine hd.flat_change (X := flight S σ α b δ) (z := start Q δ) (w := finish S Q σ α b δ)
    (T := duration S Q σ α b δ) (W := correction S Q σ α b δ) (U := fun z => 0 < q z) (R := residual S Q σ α b δ)
    hz ht hX hc hT ?_ ?_ ?_ (fun _ _ _ h h' => correction_deriv hQ.basic hσ h h')
  · filter_upwards [hh] with a ha
    obtain ⟨_,_,η,hη,h₁,h₂,_⟩ := ha
    exact ⟨η,hη,h₁,h₂⟩
  · rw [flight_zero] at hd
    rw [start_zero] at hz
    exact fun t hs => continuous_q.continuousAt.eventually
      (lt_mem_nhds (level_pos hQ.basic (level_traps hQ hd hz t hs)))
  · rw [flight_zero] at hd
    rw [start_zero] at hz
    exact fun t hs => residual_zero hQ hσ ht hd hz hn t hs α b δ

lemma start_change (hQ : Band S Q) (σ α b δ : ℝ) :
    HasDerivAt (fun a => correction S Q σ α b δ a (start Q δ a))
      (σ * moment S (V S Q) (damp S α b δ)) 0 := by
  have h := hasDerivAt_id' (0:ℝ)
  have hx := (h.mul_const δ).neg.div_const Q
  have he := (((hx.pow 2).div_const 2).const_mul (W S Q)).add_const (V S Q)
  have hh := (he.add ((h.mul_const δ).mul ((hx.div_const Q).const_mul (W S Q)))).add
    ((h.mul_const σ).mul_const (prim S (V S Q) (damp S α b δ) Q))
  simp only [correction,start,E,q_upperTurn]
  refine hh.congr_deriv ?_
  simp [prim_upper hQ (damp_cont S α b δ)]

lemma end_change (hQ : Band S Q) (hσ : σ ≠ 0) (α b δ : ℝ) :
    HasDerivAt (fun a => correction S Q σ α b δ a (finish S Q σ α b δ a))
      ((-W S ((ref S).arrival σ Q) * force S ((ref S).arrival σ Q) / (ref S).arrival σ Q) *
        deriv (land S Q σ α b δ) 0) 0 := by
  obtain ⟨⟨hl,hm⟩,he⟩ := arrival_spec hQ hσ
  have ht : 0 < land S Q σ α b δ 0 := by rw [land_zero]; exact hQ.basic.lp.trans hl
  have hd := ((moving_hit hQ hσ α b δ).1.differentiableAt (by simp)).hasDerivAt
  have hp := (prim_deriv hQ.basic (V S Q) (damp_cont S α b δ) ht).comp 0 hd
  have hh := ((V_deriv hQ.basic ht).comp 0 hd).add (((hasDerivAt_id' (0:ℝ)).mul_const σ).mul hp)
  simp only [correction,finish,E,q,zero_pow (by decide : 2 ≠ 0),zero_div,
    zero_add,mul_zero,add_zero,add_sub_cancel]
  refine hh.congr_deriv ?_
  simp [land_zero,prim_lower hQ.basic hl.le hm he]

theorem arrival_variation (hQ : Band S Q) (hσ : σ^2 = 1) (α b δ : ℝ) :
    (-W S ((ref S).arrival σ Q) * force S ((ref S).arrival σ Q) / (ref S).arrival σ Q) *
      deriv (land S Q σ α b δ) 0 = σ * moment S (V S Q) (damp S α b δ) := by
  have hσ' : σ ≠ 0 := by intro h; rw [h] at hσ; norm_num at hσ
  exact sub_eq_zero.mp (((end_change hQ hσ' α b δ).sub (start_change hQ σ α b δ)).unique
    (first_change hQ hσ α b δ))

end CrossZero.Power
