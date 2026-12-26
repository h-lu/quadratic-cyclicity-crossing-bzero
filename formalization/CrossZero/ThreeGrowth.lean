module

public import CrossZero.ThreeDerivative
public import CrossZero.PeakFibre

@[expose] public section

/-! A smooth time correction cannot reverse the strict growth
of a positive power with exponent bounded away from zero. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Peak.Three
open Saddle
variable {ι : Type*} {F : Filter ι} {J P Q K u v r b : ℝ}
  {p q k s : ι → ℝ} {A B C : ι → ℝ → ℝ}


lemma upper_lift (J : ℝ) (hk : Tendsto k F (𝓝 K)) (hs : Tendsto s F (𝓝 r))
    (ha : Lift F 2 A u) : Lift F 1 (fun i => upper J (k i) (s i) (A i)) (K*(1+r*u)) := by
  obtain ⟨w,hw⟩ := ha.slope
  have ht : Lift F 1 (fun _ t => t/J) 0 := by
    simpa only [zero_div,← div_eq_mul_inv] using
      (Lift.time (F := F) (n := 1)).mul (Lift.const J⁻¹)
  have hh := ((Lift.of_limit hk).mul ((Lift.const 1).add ((Lift.of_limit hs).mul
    (ha.lower (by decide : 1 ≤ 2))))).add (ht.mul hw)
  rw [zero_mul,add_zero] at hh
  exact hh

lemma lower_lift (J : ℝ) (hq : Tendsto q F (𝓝 Q)) (hc : Lift F 2 C v) :
    Lift F 1 (fun i => lower J (q i) (C i)) (Q*v) := by
  obtain ⟨w,hw⟩ := hc.slope
  have ht : Lift F 1 (fun _ t => t/J) 0 := by
    simpa only [zero_div,← div_eq_mul_inv] using
      (Lift.time (F := F) (n := 1)).mul (Lift.const J⁻¹)
  have hh := ((Lift.of_limit hq).mul (hc.lower (by decide : 1 ≤ 2))).sub (ht.mul hw)
  rw [zero_mul,_root_.sub_zero] at hh
  exact hh

lemma growth (hJ : 0 < J) (hP : 0 < P) (hb : 0 < b)
    (hp : Tendsto p F (𝓝 P)) (hB : Lift F 1 B b) :
    ∀ᶠ y in Inside F, 0 < test J (p y.1) (B y.1) y.2 ∧
      0 < deriv (test J (p y.1) (B y.1)) y.2 := by
  obtain ⟨w,hw⟩ := hB.slope
  have hv := (((Lift.const J).mul (Lift.of_limit hp)).mul (hB.lower (by decide : 0 ≤ 1))).add
    (Lift.time.mul hw)
  rw [zero_mul,add_zero] at hv
  filter_upwards [inside_time,hB.diff.filter_mono inside_le,
    (hB.limit.mono_left inside_le).eventually (lt_mem_nhds hb),
    (hv.limit.mono_left inside_le).eventually (lt_mem_nhds (mul_pos (mul_pos hJ hP) hb))]
    with y ht hd h₀ h₁
  rw [(test_deriv ht hd J (p y.1)).deriv]
  exact ⟨mul_pos (power_pos _ _ ht) h₀,mul_pos (div_pos (power_pos _ _ ht) ht) h₁⟩

def quotient (J p q s : ℝ) (A C : ℝ → ℝ) (t : ℝ) :=
  upper J ((p-q)/s) s A t/lower J q C t

def turnTest (J p q s : ℝ) (A C : ℝ → ℝ) := test J p (quotient J p q s A C)

theorem increasing (hJ : 0 < J) (hP : 0 < P) (hQ : 0 < Q) (hK : 0 < K)
    (hu : 0 < 1+r*u) (hv : 0 < v)
    (hp : Tendsto p F (𝓝 P)) (hq : Tendsto q F (𝓝 Q))
    (hk : Tendsto (fun i => (p i-q i)/s i) F (𝓝 K)) (hs : Tendsto s F (𝓝 r))
    (ha : Lift F 2 A u) (hc : Lift F 2 C v) :
    ∀ᶠ y in Inside F, 0 < lower J (q y.1) (C y.1) y.2 ∧
      0 < turnTest J (p y.1) (q y.1) (s y.1) (A y.1) (C y.1) y.2 ∧
      0 < deriv (turnTest J (p y.1) (q y.1) (s y.1) (A y.1) (C y.1)) y.2 := by
  have h₁ := upper_lift J hk hs ha
  have h₂ := lower_lift J hq hc
  have h₃ := h₁.div h₂ (mul_pos hQ hv).ne'
  exact ((h₂.limit.mono_left inside_le).eventually (lt_mem_nhds (mul_pos hQ hv))).and
    (growth hJ hP (div_pos (mul_pos hK hu) (mul_pos hQ hv)) hp h₃)

end CrossZero.UpperArc.Peak.Three
