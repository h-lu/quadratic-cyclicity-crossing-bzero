module

public import CrossZero.LargeOrientation

@[expose] public section

/-! The large scale has positive quadratic defect. The physical
phase defect is bounded by H times the sum of the two normalised
coefficients. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.UpperArc.Far
open Horizontal
variable {a k T β c : ℝ} {x : Data}

def m (x : Data) := x.1.1.1.1.2
def force (x : Data) := x.1.1.1.2.1
def read (c : ℝ) (x : Data) := field c (unpack x)
def slopeBound (c : ℝ) (x : Data) :=
  m x*(|q₀ (read c x).k|+|(read c x).B-Bstar (read c x).k|)

lemma read_α (c : ℝ) (x : Data) : (read c x).α = H c x*m x*x.1.1.2 := rfl
lemma read_b (c : ℝ) (x : Data) : (read c x).b = H c x*x.1.2 := rfl
lemma read_k (c : ℝ) (x : Data) : (read c x).k = (H c x*m x)^2*force x := rfl
lemma read_B (c : ℝ) (x : Data) : (read c x).B = (H c x)^2 := mul_one _
lemma read_d (c : ℝ) (x : Data) : (read c x).δ = x.2 := rfl

@[fun_prop] lemma H_c (c : ℝ) : Continuous (H c) := by unfold H;fun_prop
@[fun_prop] lemma m_c : Continuous m := by unfold m;fun_prop
@[fun_prop] lemma force_c : Continuous force := by unfold force;fun_prop
@[fun_prop] lemma k_c (c : ℝ) : Continuous (fun x => (read c x).k) := by
  simp only [read_k];fun_prop
@[fun_prop] lemma B_c (c : ℝ) : Continuous (fun x => (read c x).B) := by
  simp only [read_B];fun_prop

lemma k_zero (c a k β T : ℝ) : (read c (ref a k β T)).k = 0 := by simp [read_k,H,ref]

lemma phase_bound (hc : 0 < c) (hx : cone x) (hs : slopeBound c x ≤ 1) :
    (read c x).phaseDefect ≤ H c x*size x := by
  have hp : 0 < H c x := mul_pos hc hx.1
  have hm : 0 < m x := hx.2
  rw [Params.phaseDefect,read_α,read_b]
  refine (add_le_add_left (abs_add_le _ _) _).trans ?_
  rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_pos hp,abs_of_pos hm]
  have hv := mul_le_mul_of_nonneg_left hs (mul_nonneg hp.le (abs_nonneg x.1.1.2))
  unfold slopeBound at hv
  unfold size
  linarith

lemma phase_near (hc : 0 < c) (a k β T : ℝ) :
    ∀ᶠ x in 𝓝 (ref a k β T), cone x →
      Bstar (read c x).k < (read c x).B ∧ (read c x).phaseDefect ≤ H c x*size x := by
  let y := ref a k β T
  have hk := (k_c c).tendsto y
  rw [show (read c y).k = 0 from k_zero _ _ _ _ _] at hk
  have hq : ContinuousAt q₀ 0 := by unfold q₀;fun_prop (disch := norm_num)
  have hq' := hq.tendsto.comp hk
  have hg := Mixed.gain_smooth.continuousAt.tendsto.comp hk
  have hB := ((B_c c).tendsto y).sub (continuousAt_Bstar_zero.tendsto.comp hk)
  have hs : Tendsto (slopeBound c) (𝓝 y) (𝓝 0) := by
    have hh := (m_c.tendsto y).mul (hq'.abs.add hB.abs)
    rw [show m y = 0 from rfl,zero_mul] at hh
    exact hh
  have hu := ((m_c.tendsto y).pow 2).mul (force_c.tendsto y)
  rw [show m y = 0 from rfl,zero_pow (by decide : 2 ≠ 0),zero_mul] at hu
  filter_upwards [hs.eventually (gt_mem_nhds zero_lt_one),hk.eventually Mixed.gain_positive,
    hu.eventually_lt hg (by rw [Mixed.gain_zero];norm_num),
    hk.eventually (show ∀ᶠ t in 𝓝 (0:ℝ), 0 < 1+4*t from
      (show ContinuousAt (fun t : ℝ => 1+4*t) 0 by fun_prop).eventually (lt_mem_nhds (by norm_num)))]
    with x h₁ h₂ h₃ h₄ hx
  refine ⟨?_,phase_bound hc hx h₁.le⟩
  apply lt_of_mul_lt_mul_right _ h₂.le
  rw [Mixed.star_mul h₄,read_B]
  exact (show (read c x).k = (H c x)^2*(m x^2*force x) by rw [read_k,mul_pow,mul_assoc]).trans_lt
    (mul_lt_mul_of_pos_left h₃ (pow_pos (mul_pos hc hx.1) 2))

end CrossZero.UpperArc.Far
