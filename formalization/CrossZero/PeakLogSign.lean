module

public import CrossZero.PeakTransient

@[expose] public section

/-! A logarithmic barrier forces the product of the two positive
denominators to exceed the square root of the time coordinate. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Peak
open Horizontal Saddle
variable {a c v : ℝ} {K : Set BasePoint} {J N : ℕ}
  {b : Chart K (8+1)} {w : Weight b (N+1)} {x : Family}
variable {p : Settings} {z : Zoom}

open Center
variable {G A k T : ℝ}

variable {ι : Type*} {F : Filter ι} {X : ι → Data}
variable {f : Shot w c v a J} {g : Shot w c v (-a) J}

variable {Z : ι → Zoom}

variable {ρ : ι → ℝ} {j r : ℝ}

variable {i₀ : Shot w c v p.a J} {i₁ : Shot w c v (-p.a) J}

variable {β : ℝ} {Y R : ι → ℝ} {y : ℝ}


lemma root_log {t : ι → ℝ} (ht : Tendsto t F (𝓝 0)) (hp : ∀ᶠ i in F, 0 < t i) :
    Tendsto (fun i => Real.sqrt (t i)*Real.log (t i)) F (𝓝 0) := by
  have hh := (Real.continuous_mul_log.continuousAt.tendsto.comp ht.sqrt).mul_const 2
  simp only [Real.sqrt_zero,zero_mul,Function.comp_apply] at hh
  apply hh.congr'
  filter_upwards [hp] with i hi
  rw [Real.log_sqrt hi.le]
  ring

lemma barrier_scalar {t q u v H A G L B C d : ℝ}
    (ht : 0 < t) (hlog : Real.log t < 0) (h₀ : 2*C+2*B < -(Real.log t)/4)
    (hu : 0 < u) (hv : 0 < v) (hd : d < 0) (hB : 0 < B) (hL : 0 < L)
    (hG : 2*B*G*L < 1/4) (hH : -1 < H) (hH' : d/2 < H)
    (he : A + G*(-L*Real.log t) - H = 0)
    (ha : A ≤ d) (hb : B*A-Real.log u ≤ C) (hc : B*A-Real.log v ≤ C)
    (hq : d/2 < q*Real.sqrt t*(-L*Real.log t)) :
    0 < q*t + G*(v*u) := by
  have hx : Real.sqrt t < v*u := by
    rw [← Real.log_lt_log_iff (Real.sqrt_pos_of_pos ht) (mul_pos hv hu),
      Real.log_sqrt ht.le,Real.log_mul hv.ne' hu.ne']
    have h₁ : (1/4:ℝ)*Real.log t < 2*B*G*L*Real.log t :=
      mul_lt_mul_of_neg_right hG hlog
    have h₂ := mul_lt_mul_of_pos_left hH hB
    have h₃ : 2*B*G*L*Real.log t = 2*B*A-2*B*H := by linear_combination -2*B*he
    linarith
  have hg : -(d/2) < G*(-L*Real.log t) := by linarith
  have hp : 0 < -L*Real.log t := mul_pos_of_neg_of_neg (by linarith) hlog
  have hs := Real.sqrt_pos_of_pos ht
  have h₁ := mul_lt_mul_of_pos_right hq hs
  have h₂ := mul_lt_mul_of_pos_right hg (mul_pos hv hu)
  have h₃ := mul_lt_mul_of_neg_left hx (show d/2 < 0 by linarith)
  have h₄ : q*Real.sqrt t*(-L*Real.log t)*Real.sqrt t = q*t*(-L*Real.log t) := by
    linear_combination q*(-L*Real.log t)*(Real.mul_self_sqrt ht.le)
  apply pos_of_mul_pos_left _ hp.le
  linarith

lemma barrier_sign {t q u v H A G : ι → ℝ} {l d L B C : ℝ}
    (hd : d < 0) (hB : 0 < B) (hL : 0 < L) (ht : Tendsto t F (𝓝 0))
    (hp : ∀ᶠ i in F, 0 < t i)
    (hG : Tendsto G F (𝓝 0)) (hH : Tendsto H F (𝓝 0)) (hq : Tendsto q F (𝓝 l))
    (h : ∀ᶠ i in F, 0 < u i ∧ 0 < v i ∧ A i + G i*(-L*Real.log (t i)) - H i = 0 ∧
      A i ≤ d ∧ B*A i - Real.log (u i) ≤ C ∧ B*A i - Real.log (v i) ≤ C) :
    ∀ᶠ i in F, 0 < q i*t i + G i*(v i*u i) := by
  have hh := Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
    (show Tendsto t F (𝓝 0) ∧ ∀ᶠ i in F, t i ∈ Ioi 0 from ⟨ht,hp⟩))
  have hu := (hG.const_mul (2*B)).mul_const L
  rw [mul_zero,zero_mul] at hu
  have hv : Tendsto (fun i => q i*Real.sqrt (t i)*(-L*Real.log (t i))) F (𝓝 0) := by
    have hx := (hq.mul (root_log ht hp)).mul_const (-L)
    rw [mul_zero,zero_mul] at hx
    exact hx.congr (fun i => by ring)
  filter_upwards [hp,h,hh.eventually (eventually_lt_atBot 0),
    hh.eventually (eventually_lt_atBot (-4*(2*C+2*B))),
    hu.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4)),
    hH.eventually (lt_mem_nhds (by norm_num : (-1:ℝ) < 0)),
    hH.eventually (lt_mem_nhds (show d/2 < 0 by linarith)),
    hv.eventually (lt_mem_nhds (show d/2 < 0 by linarith))]
    with i hi ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ h₇ h₈ h₉ ha hb hc
  exact barrier_scalar hi h₇ (by dsimp only [Function.comp_apply] at h₈;linarith)
    h₁ h₂ hd hB hL h₉ ha hb h₃ h₄ h₅ h₆ hc

end CrossZero.UpperArc.Peak
