module

public import CrossZero.CornerMotion

@[expose] public section

/-! Actual turn chart and lower transit for arbitrarily small positive
dilation and arbitrarily high order in the drift estimate. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Corner
open Horizontal Fiber Saddle
variable {c s t u v a w κ y : ℝ} {p : Settings} {x : Family} {z : Plane}

variable {K : Set BasePoint} {N : ℕ} {b : Chart K (8+1)}
  {W : Weight b (N+1)} {M : ℝ}

theorem sectors (N : ℕ) :
    ∃ M : ℝ, Fits M 1 0 ∧ ∃ b : Chart (outer M) (8+1), ∃ W : Weight b (N+1),
    ∀ᶠ c in 𝓝[>] (0:ℝ), b.Slow c ∧ ∀ᶠ v in 𝓝[>] (0:ℝ), Nonempty (Pair W c v) := by
  let M := max ‖origin‖ ‖rightP‖ + 1
  have h₁ : ‖origin‖ < M := (le_max_left _ _).trans_lt (lt_add_one _)
  have h₂ : ‖rightP‖ < M := (le_max_right _ _).trans_lt (lt_add_one _)
  have hM : 1 ≤ M := by
    unfold M
    linarith [norm_nonneg origin,le_max_left ‖origin‖ ‖rightP‖]
  have hk : IsCompact (outer M) := isCompact_closedBall _ _
  obtain ⟨b⟩ := chart hk (8+1)
  obtain ⟨W⟩ := Horizontal.weight b hk (N+1)
  exact ⟨M,⟨hM,h₁,h₂⟩,b,W,((b.slow hk).filter_mono nhdsWithin_le_nhds).and (pairs W hM h₁ h₂)⟩

namespace Pair
variable (h : Pair W c v)

def difference (x : Family) :=
  W.tail c (fixedV v) (x.1,h.L x) - W.tail c (fixedV v) (x.1.flip,h.R x)
def shift (b : Chart K (8+1)) (c : ℝ) (x : Family) :=
  b.floorFactor c x.1 + b.floorFactor c x.1.flip

lemma power :
    ∃ R : Family → ℝ, ContDiffAt ℝ 8 R tip ∧
      ∀ x : Family, h.difference x = x.1.m^(N+1)*R x := by
  have hl := W.remainder_c (Nat.succ_pos _) (Nat.succ_pos _) h.left.exit h.left.norm
    (y := 0) le_rfl (V := fixedV v) contDiffAt_const
  have hg := W.remainder_c (Nat.succ_pos _) (Nat.succ_pos _) h.right.exit h.right.norm zero_le_one
    (V := fixedV v) contDiffAt_const
  have hl' : ContDiffAt ℝ 8 (W.remainder c (fixedV v)) (origin,h.L tip) := by
    rw [show h.L tip = 0 from h.L0 _];exact hl.of_le (by norm_num)
  have hg' : ContDiffAt ℝ 8 (W.remainder c (fixedV v)) (origin.flip,h.R tip) := by
    rw [flip_origin,h.R0];exact hg.of_le (by norm_num)
  let T (p : Settings) (u : ℝ) := u^(N+1) * W.remainder c (fixedV v) (p,u)
  have h₁ := h.L_c.of_le (by norm_num : (8:ℕ∞ω) ≤ 10)
  have h₂ := h.R_c.of_le (by norm_num : (8:ℕ∞ω) ≤ 10)
  refine ⟨fun x => T x.1 (h.L x)-T x.1.flip (h.R x),?_,fun x => ?_⟩
  · exact ((h₁.pow _).mul (hl'.comp _ (f := fun x : Family => (x.1,h.L x))
      (contDiffAt_fst.prodMk h₁))).sub ((h₂.pow _).mul
        (hg'.comp _ (f := fun x : Family => (x.1.flip,h.R x))
          ((Settings.flip_c.contDiffAt.comp _ (f := Prod.fst) contDiffAt_fst).prodMk h₂)))
  · simp only [difference,T,W.split,Settings.flip_m,mul_pow,mul_sub,mul_assoc]

include h in
lemma shift_c : ContinuousAt (shift b c) tip ∧ 0 < shift b c tip := by
  have hi := h.right.exit.factor_c (Nat.succ_pos _)
  rw [show atLimit (-1) 0 = origin.flip from flip_origin.symm] at hi
  refine ⟨((h.left.exit.factor_c (Nat.succ_pos _)).continuousAt.comp
    (x := tip) (f := Prod.fst) continuousAt_fst).add
      (hi.continuousAt.comp (x := tip) (f := fun x : Family => x.1.flip)
        ((Settings.flip_c (n := 1)).continuous.continuousAt.comp (f := Prod.fst) continuousAt_fst)),?_⟩
  change 0 < b.floorFactor c origin + b.floorFactor c origin.flip
  rw [flip_origin]
  exact add_pos (h.left.exit.factor_pos (Nat.succ_pos _)) (h.right.exit.factor_pos (Nat.succ_pos _))

lemma split :
    ∀ᶠ x in 𝓝 tip, h.live x → (x.1.actual c).passes (h.Q x) →
      (x.1.actual c).f (h.Q x) = x.1.δ * shift b c x + h.difference x := by
  filter_upwards [continuousAt_fst.eventually h.left.exit.floor_split,
    flip.eventually h.right.exit.floor_split,h.gates] with x hx hy hn hm ho
  change b.floor c x.1.flip = x.1.flip.δ*b.floorFactor c x.1.flip at hy
  have hv := (hn hm).1.value ho
  rw [hv,passDelta,hx,hy,Settings.flip_δ,shift,difference]
  ring

end Pair
end CrossZero.UpperArc.Corner
