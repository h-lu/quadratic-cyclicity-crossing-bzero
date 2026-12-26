module

public import CrossZero.PassageDomain

@[expose] public section

/-! The regular flight from the outgoing section to x=0. -/
noncomputable section
open Set Filter Topology Real
open scoped ContDiff
namespace CrossZero.Saddle
open Power.Negative

abbrev Mark := (Params × ℝ) × ℝ

def ini (z : Mark) : Initial := (z.1.1.field,z.1.2,z.2-1)
def landed (z : Mark) := bottomHit (ini z)
def L (z : Mark) := q (landed z).2

lemma iniC : ContDiff ℝ (⊤:ℕ∞) ini :=
  (Params.field_smooth.comp (contDiff_fst.comp contDiff_fst)).prodMk
    ((contDiff_snd.comp contDiff_fst).prodMk (contDiff_snd.sub contDiff_const))

variable {d a : ℝ}

lemma L_sign {z : Mark} (hc : Clear (ini z).1 (ini z).2) (hq : z.2 = 0) :
    (z.1.1.δ = 0 → L z = 0) ∧ (0 ≤ z.1.1.δ → 0 ≤ L z) := by
  obtain ⟨γ,hγ,h0,h1,_⟩ := clear_hit_time hc
  let T := (landed z).1
  have ht : 0 < T := hc.reaches.spec.1
  have hg : ContinuousOn γ (Icc 0 T) := hγ.continuousOn
  have he := ode_integrating_factor (a := fun t => (γ t).1) (b := fun _ => z.1.1.δ)
    (y := fun t => q (γ t)) ht.le hg.fst continuousOn_const
    (continuous_q.comp_continuousOn hg) (fun t hs =>
      (deriv_q (B := z.1.1.B) (k := z.1.1.k) (α := z.1.1.α) (b := z.1.1.b)
        (δ := z.1.1.δ) (hγ _ (Ico_subset_Icc_self hs))).hasDerivWithinAt)
    T (right_mem_Icc.mpr ht.le)
  have hz : q (γ 0) = 0 := by rw [h0]; simp [ini,q,hq]
  have hx : L z = q (γ T) := congrArg q h1.symm
  rw [hx,he,hz,zero_add]
  constructor
  · intro h; simp [h]
  · intro h
    exact mul_nonneg (exp_pos _).le (intervalIntegral.integral_nonneg ht.le
      (fun _ _ => mul_nonneg (exp_pos _).le h))

lemma L_regular (h : Power.Negative.small d) (ha : a ∈ Ioo (-rad d) 0) :
    ContDiffAt ℝ (⊤:ℕ∞) landed ((ref d,a),0) ∧
    (landed ((ref d,a),0)).2 = (0,-1) ∧
    ∀ᶠ z in 𝓝 ((ref d,a),(0:ℝ)), Clear (ini z).1 (ini z).2 := by
  obtain ⟨hc,he⟩ := lower_arc h ha
  have hv : ((ref d).field.eval (bottomHit ((ref d).field,(a,-1))).2).1 ≠ 0 := by
    rw [he, Params.field,Y_eval]; simp [q]
  obtain ⟨hs,ho⟩ := hc.smooth hv
  have ei : ini ((ref d,a),0) = ((ref d).field,(a,-1)) := by simp [ini]
  rw [← ei] at hs ho he
  exact ⟨hs.comp _ (f := ini) iniC.contDiffAt,he,iniC.continuous.continuousAt.eventually ho⟩

lemma L_pos (h : Power.Negative.small d) (ha : a ∈ Ioo (-rad d) 0) :
    0 < lastD L ((ref d,a),0) := by
  obtain ⟨hc,he,ho⟩ := L_regular h ha
  let v := fun t : ℝ => ((ref d,a),t)
  let τ := fun t => (landed (v t)).1
  let x := fun t : ℝ => (a,t-1)
  let y := fun t => (landed (v t)).2
  have hv : DifferentiableAt ℝ v 0 := by unfold v; fun_prop
  have ht : DifferentiableAt ℝ τ 0 :=
    (hc.fst.differentiableAt (by simp)).comp _ (f := v) hv
  have hy : DifferentiableAt ℝ y 0 :=
    (hc.snd.differentiableAt (by simp)).comp _ (f := v) hv
  have hx : HasDerivAt x ((0,1):Plane) 0 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_id' _).sub_const _)
  have hh : ∀ᶠ t in 𝓝 (0:ℝ), FirstHit (ref d).field (x t) Bottom (τ t) (y t) :=
    (hv.continuousAt.eventually ho).mono fun _ h' => h'.reaches.spec
  obtain ⟨γ,_,_,_,_,hd⟩ := FirstHit.det hh hx hy.hasDerivAt ht.hasDerivAt
  have hdy : lastD L ((ref d,a),0) = (deriv y 0).2 :=
    (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0
      hy.hasDerivAt).const_add 1).deriv
  have he' : y 0 = (0,-1) := he
  rw [he',det2_apply,det2_apply,Params.field,Y_eval,Y_eval] at hd
  simp only [x,q,sub_zero,zero_sub,add_neg_cancel,zero_pow (by decide : 2 ≠ 0),mul_zero,
    zero_mul,add_zero,one_mul,mul_one,show (ref d).δ = 0 from rfl,
    show (ref d).b = 0 from rfl,show (ref d).B = -d/2 from rfl] at hd
  have hp := (arc_pos h (x := a)).mpr (abs_lt.mpr
    ⟨ha.1,ha.2.trans (rad_pos h)⟩)
  have hd' := h.1
  rw [arc,div_pos_iff_of_pos_right hd',mul_pos_iff_of_pos_left (by linarith : 0 < 1+d)] at hp
  rw [hdy,hd]
  exact mul_pos (exp_pos _) (by linarith)

end CrossZero.Saddle
