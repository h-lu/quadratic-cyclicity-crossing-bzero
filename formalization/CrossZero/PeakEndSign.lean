module

public import CrossZero.PeakRising

@[expose] public section

/-! At a zero in the dominant case the logarithmic balance keeps the
positive reciprocals larger than the time corrections on both sides. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Peak
open Horizontal Saddle
variable {a c v : ℝ} {M : ℝ} {J N : ℕ}
  {b : Chart (outer M) (8+1)} {w : Weight b (N+1)} {x : Family}
variable {p : Settings} {z : Zoom}

open Center
variable {G A k T : ℝ}

variable {ι : Type*} {F : Filter ι} {X : ι → Data}
variable {f : Shot w c v a J} {g : Shot w c v (-a) J}

variable {Z : ι → Zoom}

variable {ρ : ι → ℝ} {j r : ℝ}

variable {i₀ : Shot w c v p.a J} {i₁ : Shot w c v (-p.a) J}

variable {β : ℝ} {Y R : ι → ℝ} {y : ℝ}


lemma cost_lower {t H A G u : ι → ℝ} {L B C : ℝ}
    (hB : 0 < B) (ht : Tendsto t F (𝓝 0)) (hp : ∀ᶠ i in F, 0 < t i)
    (hG : Tendsto G F (𝓝 0)) (hH : Tendsto H F (𝓝 0))
    (h : ∀ᶠ i in F, 0 < u i ∧ A i + G i*(-L*Real.log (t i)) - H i = 0 ∧
      B*A i - Real.log (u i) ≤ C) :
    ∀ᶠ i in F, Real.sqrt (t i) < u i := by
  have hh := Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
    (show Tendsto t F (𝓝 0) ∧ ∀ᶠ i in F, t i ∈ Ioi 0 from ⟨ht,hp⟩))
  have hu := (hG.const_mul B).mul_const L
  rw [mul_zero,zero_mul] at hu
  filter_upwards [hp,h,hh.eventually (eventually_lt_atBot 0),
    hh.eventually (eventually_lt_atBot (-4*(C+B))),
    hu.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4)),
    hH.eventually (lt_mem_nhds (by norm_num : (-1:ℝ) < 0))]
    with i hi ⟨h₁,h₂,h₃⟩ h₄ h₅ h₆ h₇
  rw [← Real.log_lt_log_iff (Real.sqrt_pos_of_pos hi) h₁,Real.log_sqrt hi.le]
  change B*G i*L < 1/4 at h₆
  change Real.log (t i) < -4*(C+B) at h₅
  have h₈ := mul_lt_mul_of_neg_right h₆ (show Real.log (t i) < 0 from h₄)
  have h₉ : B*G i*L*Real.log (t i) = B*A i-B*H i := by linear_combination -B*h₂
  linarith [mul_lt_mul_of_pos_left h₇ hB]

lemma Shot.end_positive (hd : p.δ = 0) (hk : p.k = -1) (f : Shot w c v p.a J)
    (hz : Tendsto Z F (𝓝 (0,p,0))) (ht : ∀ᶠ i in F, 0 < (Z i).2.2)
    (he : ∀ᶠ i in F, 0 < exponent f (Z i))
    (hr : ∀ᶠ i in F, Real.sqrt (Z i).2.2 < f.reduced (Z i)) :
    ∀ᶠ i in F, 0 < f.endpoint (Z i) := by
  have hp := lift_time (P := f.powZ) hz ((Shot.powZ_c hd hk f).of_le (by norm_num))
  obtain ⟨d,hh⟩ := lift_quotient hp hz.snd_nhds.snd_nhds ht
  have hs := (Shot.shift_c hd hk f).continuousAt.tendsto.comp hz
  have hh' := (hh.mul hs).mul hz.snd_nhds.snd_nhds.sqrt
  rw [Real.sqrt_zero,mul_zero] at hh'
  filter_upwards [ht,he,hr,hh'.eventually (gt_mem_nhds zero_lt_one)] with i hi h₁ h₂ h₃
  change (f.powZ (Z i)-f.powZ (atTime (Z i) 0))/(Z i).2.2*f.shift (Z i)*
    Real.sqrt (Z i).2.2 < 1 at h₃
  rw [f.power_vanish _ h₁,_root_.sub_zero] at h₃
  have h₄ := mul_lt_mul_of_pos_right h₃ (Real.sqrt_pos_of_pos hi)
  rw [mul_assoc,Real.mul_self_sqrt hi.le,mul_right_comm,div_mul_cancel₀ _ hi.ne',one_mul] at h₄
  rw [f.decompose] at h₂
  linarith

namespace Dominant
variable [NeBot F] (s : Dominant F Z ρ p β)
include s

theorem ends (hm : Match i₀ i₁) (hc : StrongCost F Z ρ i₀ i₁)
    (hv : ∀ᶠ i in F, 0 < (Z i).1 ∧ Both i₀ i₁ (zoom (Z i)))
    (hz : ∀ᶠ i in F, (field c (Z i)).D 1 (i₀.top (zoom (Z i))) = 0) :
    ∀ᶠ i in F, 0 < i₀.endpoint (Z i) ∧ 0 < i₁.endpoint (revZ (Z i)) := by
  obtain ⟨_,_,B,hB,C,h⟩ := hc
  have ht : ∀ᶠ i in F, 0 < (Z i).2.2 := hv.mono fun _ h => h.2.left.good.time
  have h₁ : Tendsto (fun i => scaleD c (Z i)) F (𝓝 0) := by
    simpa [Function.comp_def,scaleD] using ((scaleD_c (s := 1) c).continuous.tendsto _).comp s.lim
  have h₂ : Tendsto (fun i => gapRatio i₀ i₁ (Z i) (ρ i)) F (𝓝 0) := by
    have hh := h₁.mul (s.gapZ_limit i₀ i₁)
    rw [zero_mul] at hh
    exact hh
  have h₃ : Tendsto (fun i => logRatioU i₀ i₁ (Z i) (ρ i)) F (𝓝 0) := by
    have hh := h₁.mul (s.relative (i₀.logUnit_c.of_le (by norm_num)))
    rw [zero_mul] at hh
    unfold logRatioU
    rw [← hm.log_eq s.axis]
    exact hh
  obtain ⟨⟨_,hP,hp⟩,_,hQ,hu⟩ := s.powers_positive i₀ i₁
  apply Eventually.and
  · apply Shot.end_positive s.drift s.force i₀ s.lim ht (hu.eventually (lt_mem_nhds hQ))
    apply cost_lower (C := C) (A := fun i => originCost i₀ i₁ (Z i) (ρ i)) (L := J)
      hB s.lim.snd_nhds.snd_nhds ht h₂ h₃
    filter_upwards [hv,h,hz] with i hi ha he
    exact ⟨i₀.reduced_pos hi.1 hi.2.left,hi.2.balance _ he,ha.2.1⟩
  · apply Shot.end_positive (p := p.flip) (by simp [s.drift]) s.force i₁
      (((revZ_c (s := 1)).continuous.tendsto _).comp s.lim) ht (hp.eventually (lt_mem_nhds hP))
    apply cost_lower (C := C) (A := fun i => originCost i₀ i₁ (Z i) (ρ i)) (L := J)
      hB s.lim.snd_nhds.snd_nhds ht h₂ h₃
    filter_upwards [hv,h,hz] with i hi ha he
    exact ⟨i₁.reduced_pos (z := revZ (Z i)) hi.1 (by rw [revZ_zoom];exact hi.2.right),
      hi.2.balance _ he,ha.2.2⟩

end Dominant
end CrossZero.UpperArc.Peak
