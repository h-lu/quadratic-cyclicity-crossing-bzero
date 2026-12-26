module

public import CrossZero.DulacPassage

@[expose] public section

/-! The stable graph coincides with the prescribed parabola at the
reference parameter. A one-sided quantitative estimate gives the sign
of its splitting under the α perturbation. -/
noncomputable section
open Filter Set Topology Real Metric
namespace CrossZero.Saddle
open Power.Negative

def tilt (d α : ℝ) : Params := (-d/2,0,α,0,0)
@[simp] lemma tilt_zero (d : ℝ) : tilt d 0 = ref d := rfl
@[fun_prop] lemma tilt_cont (d : ℝ) : Continuous (tilt d) := by unfold tilt; fun_prop
def energy (d x v : ℝ) := v^d * (v - arc d x)

variable {d : ℝ}

lemma energy_der {x v : ℝ → ℝ} {s a b : ℝ} (hd : Power.Negative.small d)
    (hx : HasDerivAt x a s) (hv : HasDerivAt v b s) (hp : 0 < v s) :
    HasDerivAt (fun r => energy d (x r) (v r))
      ((v s)^d * ((b*d/v s)*(v s-arc d (x s)) + b + (1+d)*x s*a)) s := by
  have h := (hv.rpow_const (p := d) (Or.inl hp.ne')).mul
    (hv.sub ((((hx.pow 2).const_mul (1+d)).div_const 2).const_sub (top d)))
  simp_rw [energy,arc_eq hd]
  apply h.congr_deriv
  simp only [Pi.sub_apply,Pi.pow_apply]
  rw [Real.rpow_sub_one hp.ne']
  ring

lemma tilt_X (d α x v : ℝ) :
    X (tilt d α) x v = 1-v+α*v*x-d/2*x^2 := by
  simp [X,tilt,Params.B,Params.α,Params.b,Params.k]; ring

lemma tilt_Y (d α x v : ℝ) :
    Y (tilt d α) x v = x*v := by simp [Y,tilt,Params.δ]

lemma cofactor (hd : Power.Negative.small d) (α x v : ℝ) :
    d * (v - arc d x) + v + (1+d) * X (tilt d α) x v = (1+d)*α*v*x := by
  have := hd.1
  rw [tilt_X,arc]
  field_simp
  ring

lemma energy_along {α σ : ℝ} {γ : ℝ → Plane} {s : ℝ}
    (hd : Power.Negative.small d)
    (hγ : HasDerivAt γ ((σ • (tilt d α).field).eval (γ s)) s) (hp : 0 < q (γ s)) :
    HasDerivAt (fun r => energy d (γ r).1 (q (γ r)))
      (σ * (1+d)*α*(q (γ s))^d * q (γ s) * (γ s).1^2) s := by
  have hx := deriv_x hγ
  have hv : HasDerivAt (fun r => q (γ r)) (((σ • (tilt d α).field).eval (γ s)).2) s :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hγ).const_add 1
  have he : (tilt d α).field.eval (γ s) =
      (X (tilt d α) (γ s).1 (q (γ s)),(γ s).1*q (γ s)) := by
    simpa [q,tilt_Y] using field (tilt d α) (γ s).1 (q (γ s))
  rw [QuadField.eval_smul,he,Prod.smul_fst,smul_eq_mul] at hx
  rw [QuadField.eval_smul,he,Prod.smul_snd,smul_eq_mul] at hv
  have hq : HasDerivAt (fun t => q (γ t)) (σ*((γ s).1*q (γ s))) s := hv
  apply (energy_der hd hx hq hp).congr_deriv
  rw [show σ * ((γ s).1 * q (γ s)) * d / q (γ s) = σ*(γ s).1*d by field_simp]
  linear_combination σ * (γ s).1 * (q (γ s))^d * cofactor hd α (γ s).1 (q (γ s))

namespace Curves
variable (c : Curves d)

def incoming (α v : ℝ) := c.f (tilt d α,v)
def level (α v : ℝ) := energy d (c.incoming α v) v

lemma level_der : ∀ᶠ z in 𝓝 ((0:ℝ),(0:ℝ)), c.incoming z.1 z.2 < -rad d/2 ∧
    ContinuousAt (c.level z.1) z.2 ∧ (0 < z.2 →
      HasDerivAt (c.level z.1) ((1+d)*z.1*z.2^d*c.incoming z.1 z.2) z.2) := by
  have hd := c.small_d
  have ht : Tendsto (fun z : ℝ × ℝ => (tilt d z.1,z.2)) (𝓝 (0,0)) (𝓝 (ref d,0)) :=
    ((tilt_cont d).continuousAt.comp continuousAt_fst).prodMk continuousAt_snd
  have hx : c.f (ref d,0) < -rad d/2 := by rw [c.f0]; linarith [rad_pos hd]
  filter_upwards [ht.eventually (c.fc.eventually (by norm_num)),
    ht.eventually c.stable,ht.eventually (c.fc.continuousAt.eventually (gt_mem_nhds hx))]
      with z hc h hneg
  have hf : HasDerivAt (c.incoming z.1) (lastD c.f (tilt d z.1,z.2)) z.2 :=
    partial_last (n := 12) (by decide) hc
  refine ⟨hneg,?_,?_⟩
  · have hd' := hd.1
    have hx' := hf.continuousAt
    have ha : Continuous (arc d) := by unfold arc; fun_prop
    exact (Real.continuous_rpow_const hd'.le).continuousAt.mul
      (continuousAt_id.sub (ha.continuousAt.comp hx'))
  intro hp
  apply (energy_der hd hf (hasDerivAt_id' z.2) hp).congr_deriv
  let x := c.incoming z.1 z.2
  change lastD c.f (tilt d z.1,z.2) * Y (tilt d z.1) x z.2 = X (tilt d z.1) x z.2 at h
  rw [tilt_Y] at h
  apply mul_left_cancel₀ hp.ne'
  dsimp only [x] at h
  field_simp
  linear_combination cofactor hd z.1 (c.incoming z.1 z.2) z.2 +
    (1+d)*h

lemma level_zero (α : ℝ) : c.level α 0 = 0 := by
  simp [level,energy,Real.zero_rpow c.small_d.1.ne']

lemma level_bounds : ∀ᶠ z in 𝓝 ((0:ℝ),(0:ℝ)), 0 < z.2 →
    (0 ≤ z.1 → c.level z.1 z.2 ≤ -(rad d/2) * z.1 * z.2^(d+1)) ∧
    (z.1 = 0 → c.level z.1 z.2 = 0) := by
  have hd := c.small_d.1
  have hr := rad_pos c.small_d
  obtain ⟨r,hr',hs⟩ := Metric.eventually_nhds_iff.mp c.level_der
  filter_upwards [ball_mem_nhds ((0:ℝ),(0:ℝ)) hr'] with z hz hv
  rw [mem_ball,Prod.dist_eq,max_lt_iff,dist_zero_right z.2,Real.norm_eq_abs,abs_of_pos hv] at hz
  let F := fun t : ℝ => c.level z.1 t + rad d/2 * z.1 * t^(d+1)
  let D := fun t : ℝ => (1+d)*z.1*t^d*(c.incoming z.1 t + rad d/2)
  have hall (t) (ht : t ∈ Icc 0 z.2) := hs (y := (z.1,t)) (by
    rw [Prod.dist_eq,max_lt_iff,dist_zero_right t,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact ⟨hz.1,ht.2.trans_lt hz.2⟩)
  have hc : ContinuousOn F (Icc 0 z.2) := by
    intro t ht
    exact ((hall t ht).2.1.add (continuousAt_const.mul
      (Real.continuous_rpow_const (by linarith : 0 ≤ d+1)).continuousAt)).continuousWithinAt
  have hD (t) (ht : t ∈ Ioo 0 z.2) : HasDerivAt F (D t) t := by
    have h := (hall _ (Ioo_subset_Icc_self ht)).2.2 ht.1
    have h' := ((hasDerivAt_id' t).rpow_const (p := d+1)
      (Or.inl ht.1.ne')).const_mul (rad d/2*z.1)
    apply (h.add h').congr_deriv
    rw [add_sub_cancel_right]
    unfold D; ring
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope F D hv hc hD
  have he' : c.level z.1 z.2 + rad d/2 * z.1 * z.2^(d+1) =
      (1+d)*z.1*t^d*(c.incoming z.1 t + rad d/2)*z.2 := by
    rw [sub_zero] at he
    have hz' : F 0 = 0 := by
      simp [F,c.level_zero,Real.zero_rpow (by linarith : d+1 ≠ 0)]
    rw [hz',sub_zero] at he
    exact ((eq_div_iff hv.ne').mp he).symm
  constructor
  · intro ha
    have hx : c.incoming z.1 t + rad d/2 ≤ 0 := by
      have h := (hall t (Ioo_subset_Icc_self ht)).1
      linarith
    have hp := ht.1
    have hneg := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ (1+d)*z.1*t^d) hx) hv.le
    linarith
  · intro ha
    simpa [ha] using he'

lemma stable_arc : ∀ᶠ v in 𝓝[>] (0:ℝ), v = arc d (c.f (ref d,v)) ∧
    c.f (ref d,v) ∈ Ioo (-rad d) 0 := by
  have ht : Tendsto (fun v : ℝ => ((0:ℝ),v)) (𝓝[>] 0) (𝓝 (0,0)) :=
    tendsto_const_nhds.prodMk_nhds nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,ht.eventually c.level_bounds,ht.eventually c.level_der]
    with v hv he hd
  have hp : 0 < v := hv
  have h : v^d * (v - arc d (c.f (ref d,v))) = 0 := (he hp).2 rfl
  have heq := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (Real.rpow_pos_of_pos hp d).ne')
  have hx : |c.f (ref d,v)| < rad d := (arc_pos c.small_d).mp (heq ▸ hp)
  have hh : c.f (ref d,v) < -rad d/2 := hd.1
  exact ⟨heq,(abs_lt.mp hx).1,by linarith [rad_pos c.small_d]⟩

end Curves
end CrossZero.Saddle
