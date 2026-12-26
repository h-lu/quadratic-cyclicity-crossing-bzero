module

public import CrossZero.TwinEventual

@[expose] public section

/-! Sign of B-Bstar and control of the physical phase defect
in the simultaneous-contact chart. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.UpperArc.Twin
open Horizontal
variable {c a k T β γ : ℝ} {x : Data}

def read (c : ℝ) (x : Data) := field c (Z x)
lemma read_B (c : ℝ) (x : Data) : (read c x).B = (c*radius x)^2*G x := rfl
lemma read_b (c : ℝ) (x : Data) : (read c x).b = c*radius x*coeff x := rfl
lemma read_k (c : ℝ) (x : Data) : (read c x).k = (c*radius x)^2*K x := by
  change (c*radius x*1)^2*K x = _
  rw [mul_one]
lemma read_α (c : ℝ) (x : Data) : (read c x).α = c*radius x*tilt x := by
  change c*radius x*1*tilt x = _
  rw [mul_one]

lemma phase_bound (hc : 0 < c) (hx : 0 < radius x)
    (h : |q₀ (read c x).k| + |(read c x).B-Bstar (read c x).k| ≤ 2) :
    (read c x).phaseDefect ≤ 2*(c*radius x*mag x) := by
  have hr := mul_pos hc hx
  rw [Params.phaseDefect,read_b,read_α]
  refine (add_le_add_left (abs_add_le _ _) _).trans ?_
  simp only [abs_mul,abs_of_pos hc,abs_of_pos hx]
  have ht := mul_le_mul_of_nonneg_left h (mul_nonneg hr.le (abs_nonneg (tilt x)))
  unfold mag
  linarith [mul_nonneg hr.le (abs_nonneg (coeff x))]

lemma phase_near (hc : 0 < c) (hg : γ < k) (a β T : ℝ) :
    ∀ᶠ x in 𝓝 (ref a k β γ T), 0 < radius x →
      (read c x).B < Bstar (read c x).k ∧ (read c x).phaseDefect ≤ 2*(c*radius x*mag x) := by
  let p := ref a k β γ T
  have hk : Tendsto (fun x => (read c x).k) (𝓝 p) (𝓝 0) := by
    simp only [read_k]
    have hh : Continuous (fun x => (c*radius x)^2*K x) := by unfold K;fun_prop
    simpa [p,ref,radius] using hh.tendsto p
  have hB : Tendsto (fun x => (read c x).B) (𝓝 p) (𝓝 0) := by
    simp only [read_B]
    have hh : Continuous (fun x => (c*radius x)^2*G x) := by unfold G;fun_prop
    simpa [p,ref,radius] using hh.tendsto p
  have hq : ContinuousAt q₀ 0 := by unfold q₀;fun_prop (disch := norm_num)
  have hs := (hq.tendsto.comp hk).abs.add (hB.sub (continuousAt_Bstar_zero.tendsto.comp hk)).abs
  have hG : Tendsto G (𝓝 p) (𝓝 γ) := (show Continuous G by unfold G;fun_prop).tendsto _
  have hK : Tendsto K (𝓝 p) (𝓝 k) := (show Continuous K by unfold K;fun_prop).tendsto _
  have hh := hG.mul (Mixed.gain_smooth.continuousAt.tendsto.comp hk)
  filter_upwards [hs.eventually (gt_mem_nhds (show |q₀ 0| + |0-Bstar 0| < 2 by norm_num [q₀,Bstar_zero])),
    hk.eventually Mixed.gain_positive,hh.eventually_lt hK (by simpa [Mixed.gain_zero] using hg),
    hk.eventually (show ∀ᶠ t in 𝓝 (0:ℝ), 0 < 1+4*t from
      (show ContinuousAt (fun t : ℝ => 1+4*t) 0 by fun_prop).eventually (lt_mem_nhds (by norm_num)))]
    with x h₁ h₂ h₃ h₄ hx
  refine ⟨?_,phase_bound hc hx h₁.le⟩
  apply lt_of_mul_lt_mul_right _ h₂.le
  rw [Mixed.star_mul h₄,read_B,read_k,mul_assoc]
  simp only [Function.comp_apply,read_k] at h₃
  exact mul_lt_mul_of_pos_left h₃ (pow_pos (mul_pos hc hx) _)

end CrossZero.UpperArc.Twin
