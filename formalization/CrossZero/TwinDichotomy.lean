module

public import CrossZero.TwinNumerator

@[expose] public section

/-! The normalized numerator is either uniformly of one sign
or increasing at a rate comparable to the magnitude of the defects. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.UpperArc.Twin
open Horizontal
variable {N : ℕ} {v c a k T M β γ : ℝ}
  {b : Chart (outer M) (3+1)} {w : Weight b (N+1)}

lemma dichotomy {U V S D L d κ ε m b a : ℝ}
    (hm : m = |b|+|a|) (ha : 0 ≤ a)
    (hL : 1+|U| ≤ L) (hd : d ≤ V) (hκ : κ*L = 1/4)
    (hd' : 0 < d) (he : ε ≤ 1/4) (he' : ε ≤ κ*d/2)
    (hu : |S-(-b+a*U)| ≤ ε*m) (hv : |D-a*V| ≤ ε*m) :
    (a < κ*m → (0 ≤ b → S ≤ -(ε*m)) ∧ (b < 0 → ε*m ≤ S)) ∧
    (κ*m ≤ a → ε*m ≤ D) := by
  have hp : 0 ≤ m := hm.symm ▸ add_nonneg (abs_nonneg _) (abs_nonneg _)
  rw [abs_of_nonneg ha] at hm
  have hε := mul_le_mul_of_nonneg_right he hp
  constructor
  · intro hl
    have h₁ := mul_le_mul_of_nonneg_left hL ha
    have h₂ := mul_le_mul_of_nonneg_right hl.le (show 0 ≤ L by linarith [abs_nonneg U])
    have h₃ := congrArg (· * m) hκ
    constructor
    · intro hb
      rw [abs_of_nonneg hb] at hm
      linarith [(abs_le.mp hu).2,mul_le_mul_of_nonneg_left (le_abs_self U) ha]
    intro hb
    rw [abs_of_neg hb] at hm
    linarith [(abs_le.mp hu).1,mul_le_mul_of_nonneg_left (neg_le_abs U) ha]
  · intro hl
    linarith [(abs_le.mp hv).1,mul_le_mul_of_nonneg_left hd ha,
      mul_le_mul_of_nonneg_right hl hd'.le,mul_le_mul_of_nonneg_right he' hp]

def Control (c κ ε : ℝ) (B : Data → ℝ) (x : Data) :=
  ContDiffAt ℝ 3 B x ∧
  (0 ≤ tilt x → |drift x| ≤ c*radius x*mag x →
    (tilt x < κ*mag x → (0 ≤ coeff x → B x ≤ -(ε*mag x)) ∧
      (coeff x < 0 → ε*mag x ≤ B x)) ∧
    (κ*mag x ≤ tilt x → ε*mag x ≤ diff B x))

theorem controlled (h : Touch (bounded a k β γ) T)
    (f : Side w c v a k T) (g : Side w c v (-a) k T) (hs : a = 0 → f.L = g.L) :
    ∃ κ > 0, ∃ ε > 0, ∀ᶠ x in 𝓝 (ref a k β γ T), Control c κ ε (bracket f g) x := by
  let p := ref a k β γ T
  have hr : Regular (K p) (height p) := f.entrance.reg
  have hg : G p < K p := h.below f.entrance.reg
  have hd := tiltWeight_pos hr hg
  let d := diff tiltWeight p/2
  let L := 1+|tiltWeight p|+1
  let κ := 1/4/L
  let ε := min (1/4) (κ*d/2)
  have hL : 0 < L := by unfold L;positivity
  have hκ : 0 < κ := by unfold κ;positivity
  have hd' : 0 < d := half_pos hd
  have he : 0 < ε := by unfold ε;positivity
  have hc : ContinuousAt (fun y => 1+|tiltWeight y|) p :=
    continuousAt_const.add (tiltWeight_c hr 0).continuousAt.abs
  have ht := (diff_c (n := 0) (tiltWeight_c hr 0)).continuousAt
  obtain ⟨h₁,h₂⟩ := residual_small h f g hs
  refine ⟨κ,hκ,ε,he,?_⟩
  filter_upwards [nearby f.entrance.reg a β γ,(bracket_c f g β γ).eventually (by simp),
    h₁.bound rfl c he,h₂.bound rfl c he,hc.eventually (gt_mem_nhds (show 1+|tiltWeight p| < L
      from lt_add_one _)),ht.eventually (lt_mem_nhds (half_lt_self hd))]
    with x hx hB hu hv hi hj
  refine ⟨hB,fun ha hδ => ?_⟩
  have hh := hv hδ
  rw [bracket_diff f g hx hB] at hh
  exact dichotomy rfl ha hi.le hj.le (div_mul_cancel₀ _ hL.ne') hd' (min_le_left _ _)
    (min_le_right _ _) (hu hδ) hh

end CrossZero.UpperArc.Twin
