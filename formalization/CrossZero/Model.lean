module

public import CrossZero.Reuse.Model

@[expose] public section

attribute [local instance 2000] CrossZero.QuadField.toEuclid._proof_2

/-! Definitions in §§1 and 2, in the original (x,y) coordinates. -/

noncomputable section
open Filter Set Metric Topology

namespace CrossZero

abbrev Plane := ℝ × ℝ
abbrev Orbit := Set Plane
abbrev Graphic := Set PoincareDisc

def q (z : Plane) : ℝ := 1 + z.2

@[fun_prop] lemma continuous_q : Continuous q := continuous_const.add continuous_snd

/-- Equation (1.2), with its first x² coefficient equal to B. -/
def Y (B k α b δ : ℝ) : QuadField := chartField (2 * B - 1) k α b δ

@[simp] theorem Y_eval (B k α b δ : ℝ) (z : Plane) :
    (Y B k α b δ).eval z =
      (1 - q z - k * q z ^ 2 + (b + α * q z) * z.1 + B * z.1 ^ 2,
        z.1 * q z + δ) := by
  rcases z with ⟨x,y⟩
  rw [Y, chartField_eval]
  simp only [q, Prod.mk.injEq]
  exact ⟨by ring, trivial⟩

@[simp] lemma Y_p20 (B k α b δ : ℝ) : (Y B k α b δ).p20 = B := by
  change (1 + (2 * B - 1)) / 2 = B
  ring

@[simp] lemma Y_zero (B : ℝ) : Y B 0 0 0 0 = X_B B :=
  (X_B_eq_chartField B).symm

/-- Freezing the last four parameters freezes the original perturbation. -/
theorem Y_sub_base (B k α b δ : ℝ) :
    Y B k α b δ - X_B B = Y 0 k α b δ - X_B 0 := by
  ext
  all_goals first | rfl | change (1 + (2 * B - 1)) / 2 - B =
    (1 + (2 * 0 - 1)) / 2 - 0; ring

theorem Y_dist_sq (B k α b δ E : ℝ) :
    ‖Y B k α b δ - X_B E‖ ^ 2 =
      (B - E)^2 + 6 * k^2 + (b + α)^2 + α^2 + δ^2 := by
  rw [QuadField.norm_sq_eq]
  change (-k - 0)^2 + (b + α - 0)^2 + (-(1 + 2 * k) - -1)^2 +
    ((1 + (2 * B - 1)) / 2 - E)^2 + (α - 0)^2 + (-k - 0)^2 +
    (δ - 0)^2 + (1 - 1)^2 + (0 - 0)^2 + (0 - 0)^2 + (1 - 1)^2 + (0 - 0)^2 = _
  ring

abbrev H : Graphic := hemicycle

theorem H_eq :
    H = closure (poincareEmbed '' {z : Plane | q z = 0}) ∪ equatorPos := by
  refine le_antisymm (union_subset_union_left _ subset_closure) ?_
  exact union_subset (closure_minimal subset_union_left isClosed_hemicycle) subset_union_right

/-- The two finite arcs in (2.2). The argument d is positive where used. -/
def chain (d : ℝ) : Graphic :=
  let I := Icc (-(Real.sqrt d)⁻¹) (Real.sqrt d)⁻¹
  (fun x => poincareEmbed (x,-1)) '' I ∪
  (fun x => poincareEmbed (x,(1 + 2*d) * (1 - d*x^2) / (2*d) - 1)) '' I

theorem chain_nonempty (d : ℝ) : (chain d).Nonempty := by
  have ht : 0 ≤ (Real.sqrt d)⁻¹ := by positivity
  exact ⟨_, Or.inl ⟨0, ⟨neg_nonpos.mpr ht,ht⟩,rfl⟩⟩

theorem chain_compact (d : ℝ) : IsCompact (chain d) := by
  apply IsCompact.union <;> apply isCompact_Icc.image <;>
    apply continuous_poincareEmbed.comp <;> fun_prop

def boundary (B : ℝ) : Graphic := if B < 0 then chain (-B) else H

theorem boundary_nonempty (B : ℝ) : (boundary B).Nonempty := by
  unfold boundary
  split
  · exact chain_nonempty _
  · exact nonempty_hemicycle

theorem boundary_compact (B : ℝ) : IsCompact (boundary B) := by
  unfold boundary
  split
  · exact chain_compact _
  · exact isCompact_hemicycle

/-- Counts all isolated orbits contained in the given open tube.
No two-sided Hausdorff test is imposed on an orbit being counted. -/
def N (X : QuadField) (G : Graphic) (ρ : ℝ) : ℕ∞ :=
  cycleMultiplicityIn X (InTube G ρ)

def capacity (B η ρ : ℝ) : ℕ∞ :=
  ⨆ (X : QuadField) (_ : ‖X - X_B B‖ < η), N X (boundary B) ρ

def cyclicity (B : ℝ) : ℕ∞ :=
  ⨅ (η : ℝ) (_ : 0 < η) (ρ : ℝ) (_ : 0 < ρ), capacity B η ρ

def fixedCount (B : ℝ) : ℕ := if B < 0 then 2 else 3

def q₀ (k : ℝ) := 2 / (1 + Real.sqrt (1 + 4*k))
def Bstar (k : ℝ) := (1 - q₀ k) / (2 - q₀ k)
def kInf (B α : ℝ) := B * (1+B) * α^2 / ((1-B) * (1+2*B)^2)

/-- First applicable row in the table on p.3. -/
def bound (B k α : ℝ) : ℕ :=
  if α ≠ 0 ∧ k < 0 ∧ Bstar k < B then 3
  else if α ≠ 0 ∧ 0 < B ∧ 0 ≤ k ∧ k < kInf B α then 3
  else if α ≠ 0 ∧ B ≠ Bstar k then 2
  else if α = 0 ∧ k < 0 ∧ Bstar k < B then 2
  else 1

lemma bound_le_three (B k α : ℝ) : bound B k α ≤ 3 := by
  unfold bound
  split_ifs <;> decide

lemma bound_le_two {B k α : ℝ} (hB : B ≤ 0) (hs : B ≤ Bstar k) : bound B k α ≤ 2 := by
  unfold bound
  split_ifs <;> first | decide | grind

lemma Bstar_zero : Bstar 0 = 0 := by norm_num [Bstar,q₀]

lemma continuousAt_Bstar_zero : ContinuousAt Bstar 0 := by
  have hq : ContinuousAt q₀ 0 := by
    unfold q₀
    fun_prop (disch := norm_num)
  exact (continuousAt_const.sub hq).div (continuousAt_const.sub hq) (by norm_num [q₀])

/-- A simultaneous realization by orbit images, with the multiplicities
verified via the actual return map. -/
def Realizes (X : QuadField) (G : Graphic) (m : ℕ) (ε : ℝ) : Prop :=
  ∃ γ : Fin m → Orbit, Function.Injective γ ∧
    ∀ i, IsLimitCycle X (γ i) ∧ IsHyperbolic X (γ i) ∧ cycleHausdorffDist (γ i) G < ε

def SharpAt (B : ℝ) (m : ℕ) : Prop :=
  ∀ ε > 0, ∃ X : QuadField, X.p20 = B ∧ ‖X - X_B B‖ < ε ∧
    Realizes X (boundary B) m ε

def UniformUpper : Prop :=
  ∃ ρ > 0, ∃ η > 0, ∀ X : QuadField, ‖X - X_B 0‖ < η → N X H ρ ≤ 3

def FixedBases : Prop :=
  ∃ r > 0, ∀ B : ℝ, |B| < r →
    cyclicity B = fixedCount B ∧ SharpAt B (fixedCount B)

/-- Theorem 1. The epsilon and sequence forms of sharpness agree. -/
def Theorem1 : Prop := UniformUpper ∧ SharpAt 0 3 ∧ FixedBases

def ProjectionUpper : Prop :=
  ∃ ρ > 0, ∃ η > 0, ∀ B k α b δ : ℝ,
    Real.sqrt (B^2 + k^2 + α^2 + b^2 + δ^2) < η →
    N (Y B k α b δ) H ρ ≤ bound B k α

/-- Theorem 2, second assertion, with simultaneous convergence of the
maximum distance expressed by a uniform quantifier over the finite family. -/
def ProjectionSharp : Prop :=
  ∀ B k α : ℕ → ℝ, Tendsto B atTop (𝓝 0) → Tendsto k atTop (𝓝 0) →
    Tendsto α atTop (𝓝 0) →
    ∃ b δ : ℕ → ℝ, Tendsto b atTop (𝓝 0) ∧ Tendsto δ atTop (𝓝 0) ∧
      ∀ ε > 0, ∀ᶠ j in atTop,
        Realizes (Y (B j) (k j) (α j) (b j) (δ j)) H (bound (B j) (k j) (α j)) ε

def Theorem2 : Prop := ProjectionUpper ∧ ProjectionSharp

end CrossZero
