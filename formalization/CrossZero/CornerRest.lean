module

public import CrossZero.CornerRelabel
public import CrossZero.CornerDivision

@[expose] public section

/-! The divided expressions have no remainder on the physical side
of each moving boundary. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Corner
open Horizontal Fiber Saddle
variable {c s t u v a w κ y : ℝ} {p : Settings} {x : Family} {z : Zoom}

variable {K : Set BasePoint} {N : ℕ} {b : Chart K (8+1)}
  {W : Weight b (N+1)} {M : ℝ}
open Peak (atTime)

open Center
open Peak (onAxis zoom_onAxis adjustTime)
open Pole (lin quad rest split_axes axisSlice)
namespace Pair
variable (h : Pair W c v) {G₀ A₀ : ℝ} {y : Data}

lemma R_rest (G A : ℝ) : ∀ᶠ y in 𝓝 (seed G A), 0 < rad y.1 → rest h.R₀ y = 0 :=
  ((seed_i G A).eventually h.ρ_axis).mono fun _ hi => hi

lemma change_t (G A : ℝ) : Tendsto h.change (𝓝 (seed G A)) (𝓝 (seed G A)) := by
  simpa only [change0] using (h.change_c G A).continuousAt.tendsto

lemma H_rest (G A : ℝ) : ∀ᶠ y in 𝓝 (seed G A), h.allowed (chartZ c y) →
    rest h.H₀ (h.change y) = 0 ∧ h.H₀ (h.change y) = h.H₁ (chartZ c y) := by
  have ht := seed_f c G A
  filter_upwards [ht.eventually h.project_live,ht.eventually h.e.access,
    ht.eventually (h.e.project_t.eventually h.H₁_axis)] with y hp he hh hy
  let x := zoom (chartZ c y)
  let i := (h.change y).1.1.1
  have ha : x.1.m = rad y.1 := by
    simp only [x,zoom,Settings.stretch,chartZ_m,mul_one];rfl
  have hv : onAxis c (h.e.project x) = h.inward (onAxis c i) := by
    have hs : h.e.sliceOf x = i := by
      change (((x.1.m,x.1.k),(h.e.direct x).2),x.1.a) = _
      rw [ha];rfl
    rw [inward,zoom_onAxis,End.project,hs,ha]
    rfl
  have hu := hh (hp hy.2).1
  change h.H₁ (onAxis c (h.e.project x)) = 0 at hu
  rw [hv] at hu
  refine ⟨hu,?_⟩
  have h₀ : zoom (chartZ c (h.change y)) = h.e.direct x := rfl
  rw [H₀,inward,h₀,show h.e.back (h.e.direct x) = x from (he hy.2.2).2]
  rfl

end Pair
end CrossZero.UpperArc.Corner
