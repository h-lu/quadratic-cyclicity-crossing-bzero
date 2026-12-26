module

public import CrossZero.SaddleProfile

@[expose] public section

/-! Two cubic primitives on the closed saddle interval. At a lower
root the cubic of the positive square root is still differentiable. -/
noncomputable section
open Set Filter Topology Real
namespace CrossZero.Power.Upper

def rho (S : Data) (r : ℝ) := density S (V S S.U) (fun _ => 1) r
def body (S : Data) (r : ℝ) := W S r * Melnikov.cubic (radicand S r)
def arm (S : Data) (r : ℝ) := body S r / side S r
def tilt (S : Data) (r : ℝ) := r / central S - 1
def gain (S : Data) (r : ℝ) := 3 - profile S r/pole S

variable {S : Data} {M r : ℝ}

lemma rho_eq (S : Data) (r : ℝ) : rho S r = W S r * √(radicand S r) / r := by
  rw [rho,density,mul_one]
  rfl

lemma rho_nonneg (S : Data) (hr : 0 < r) : 0 ≤ rho S r := density_nn hr zero_le_one

lemma body_eq (S : Data) (hr : 0 < r) : body S r = rho S r * r * radicand S r := by
  rw [body,rho_eq,div_mul_cancel₀ _ hr.ne',Melnikov.cubic]
  ring

lemma body_zero (hr : 0 < r) (hv : V S S.U ≤ V S r) : body S r = 0 := by
  have he : √(radicand S r) = 0 := width_zero hr hv
  simp [body,Melnikov.cubic,he]

lemma body_deriv (h : Saddle S M) (hr : 0 < r) :
    HasDerivAt (body S) (rho S r * (3*force S r - S.d/2*radicand S r)) r := by
  have hw := W_pos S hr
  have hd := ((((V_deriv h.basic hr).const_sub (V S S.U)).const_mul 2).div (W_deriv S hr) hw.ne')
  refine ((W_deriv S hr).mul ((Melnikov.cubic_deriv _).comp r hd)).congr_deriv ?_
  rw [rho_eq]
  simp only [Function.comp_apply,Pi.div_apply,Melnikov.cubic,radicand]
  field_simp
  ring

lemma force_tilt (h : Saddle S M) (r : ℝ) :
    force S r = -side S r * tilt S r := by
  rw [h.force_eq,Melnikov.force_factor h.pos,side,tilt,central]
  have h₁ : 0 < S.U - 1 := by linarith [h.low,h.high]
  have h₂ := h.pos
  field_simp
  ring

lemma beta_tilt (h : Saddle S M) (r : ℝ) :
    r/S.U - S.d/2*side S r = tilt S r/pole S + defect S/2*side S r := by
  have hp : 0 < S.U - 2 := h.pole_pos
  have h₁ : 0 < S.U - 1 := by linarith
  have h₂ := h.pos
  unfold tilt defect pole central side
  field_simp
  ring

set_option maxHeartbeats 500000 in
lemma arm_deriv (h : Saddle S M) (hr : 0 < r) (hu : r < S.U) :
    HasDerivAt (arm S) (rho S r *
      (-gain S r * tilt S r + defect S/2*(radicand S r/side S r))) r := by
  have hp := side_pos h hu
  refine ((body_deriv h hr).div (side_deriv S r) hp.ne').congr_deriv ?_
  rw [body_eq S hr,force_tilt h,gain,profile_eq h hr hu]
  have he := beta_tilt h r
  have hU := h.pos
  have hn := h.pole_pos
  linear_combination (norm := (field_simp; ring)) (rho S r * radicand S r / side S r^2) * he

lemma arm_le (h : Saddle S M) (hd : 0 < defect S) (hr : 0 < r) (hu : r ≤ S.U) :
    0 ≤ arm S r ∧ arm S r ≤ rho S r * r * side S r * pole S := by
  rcases hu.eq_or_lt with rfl|hr'
  · simp [arm,side_saddle h]
  have hs := side_pos h hr'
  have hn := rho_nonneg S hr
  have hp := h.pole_pos
  by_cases he : 0 ≤ radicand S r
  · rw [arm,body_eq S hr]
    refine ⟨by positivity,?_⟩
    have hb := profile_le h hd hr hu
    rw [profile_eq h hr hr',div_le_iff₀ (sq_pos_of_pos hs)] at hb
    rw [div_le_iff₀ hs]
    linarith [mul_le_mul_of_nonneg_left hb (mul_nonneg hn hr.le)]
  rw [arm,body_eq S hr,rho_eq,Real.sqrt_eq_zero_of_nonpos (le_of_not_ge he)]
  simp

lemma arm_cont (h : Saddle S M) (hd : 0 < defect S) : ContinuousOn (arm S) (Icc S.l S.U) := by
  intro r hr
  have hp := h.basic.lp.trans_le hr.1
  rcases hr.2.eq_or_lt with he|he
  · subst r
    have hc : ContinuousAt (fun r => rho S r * r * side S r * pole S) S.U := by
      have ho : ContinuousAt (rho S) S.U :=
        (density_continuous S _ continuousOn_const).continuousAt (Ioi_mem_nhds h.pos)
      exact ((ho.mul continuousAt_id).mul (side_deriv S _).continuousAt).mul continuousAt_const
    have ht := hc.tendsto
    simp only [side_saddle h,mul_zero,zero_mul] at ht
    have he : arm S S.U = 0 := by simp [arm,side_saddle h]
    rw [ContinuousWithinAt,he]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (ht.mono_left nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact (arm_le h hd (h.basic.lp.trans_le ht.1) ht.2).1
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (arm_le h hd (h.basic.lp.trans_le ht.1) ht.2).2
  exact (arm_deriv h hp he).continuousAt.continuousWithinAt

lemma gain_anti (h : Saddle S M) (hd : 0 < defect S) :
    AntitoneOn (gain S) (Ioo 0 S.U) := fun _ hx _ hy hxy =>
  sub_le_sub_left (div_le_div_of_nonneg_right (profile_mono h hd hx hy hxy) h.pole_pos.le) _

lemma gain_at_center (h : Saddle S M) (hd : 0 < defect S) :
    gain S (central S) ∈ Icc (2:ℝ) 3 := by
  have hc := h.center_inside
  have hu := profile_le h hd hc.1 hc.2.le
  have he : V S (central S) < V S S.U := by
    have hm := h.middle (by linarith [h.central_pos] : 1/2 ≤ central S)
      (by linarith [h.central_lt]) h.high.le le_rfl
    linarith [W_pos S hc.1]
  have hp : 0 < profile S (central S) := by
    rw [profile_eq h hc.1 hc.2,radicand]
    exact div_pos (div_pos (by linarith) (W_pos S hc.1)) (sq_pos_of_pos (side_pos h hc.2))
  unfold gain
  exact ⟨by linarith [(div_le_one h.pole_pos).mpr hu],
    sub_le_self _ (div_pos hp h.pole_pos).le⟩

end CrossZero.Power.Upper
