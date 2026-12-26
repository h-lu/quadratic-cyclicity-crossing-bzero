module

public import CrossZero.CornerAffine

@[expose] public section

/-! Fix the coordinate w times the endpoint unit when the two
defects vary. Then accessibility on the projected centre is exact. -/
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
abbrev pole (G A : ℝ) : Zoom := (0,profile 1 0 G A,0)

def inward (z : Zoom) := atTime z (h.e.back (zoom z)).2
def change (x : Data) := adjustTime x (h.e.direct (zoom (chartZ c x))).2
def R₀ (x : Data) := h.ρ (chartZ c x)
def H₀ (x : Data) := h.H₁ (h.inward (chartZ c x))

@[simp] lemma seed_Z (c G A : ℝ) : chartZ c (seed G A) = pole G A := chartZ_origin ..
@[simp] lemma zoom_pole (G A : ℝ) : zoom (pole G A) = tip := face rfl rfl rfl
lemma seed_c (c G A : ℝ) (n : ℕ) : ContDiffAt ℝ n (chartZ c) (seed G A) :=
  chartZ_c c 1 0 0 G A n
lemma seed_t (c G A : ℝ) : Tendsto (chartZ c) (𝓝 (seed G A)) (𝓝 (pole G A)) :=
  chartZ_limit c 1 0 0 G A
lemma seed_f (c G A : ℝ) : Tendsto (zoom ∘ chartZ c) (𝓝 (seed G A)) (𝓝 tip) :=
  (zoom_t (p := profile 1 0 G A) rfl rfl rfl).comp (seed_t c G A)
lemma seed_i (G A : ℝ) : Tendsto (fun x : Data => x.1.1.1) (𝓝 (seed G A)) (𝓝 mid) :=
  continuousAt_fst.fst.fst.tendsto

@[simp] lemma inward0 (G A : ℝ) : h.inward (pole G A) = pole G A := by
  rw [inward,zoom_pole,h.e.back0];rfl
@[simp] lemma change0 (G A : ℝ) : h.change (seed G A) = seed G A := by
  rw [change,seed_Z,zoom_pole,h.e.direct0];rfl

lemma inward_c (G A : ℝ) : ContDiffAt ℝ 19 h.inward (pole G A) := by
  have hb := h.e.back_c
  rw [← zoom_pole G A] at hb
  exact Peak.atTime_c.contDiffAt.comp (pole G A)
    (f := fun z => (z,(h.e.back (zoom z)).2))
    (contDiffAt_id.prodMk (hb.comp _ (f := zoom) zoom_c.contDiffAt).snd)

lemma change_c (G A : ℝ) : ContDiffAt ℝ 19 h.change (seed G A) := by
  have hb := h.e.direct_c
  rw [← zoom_pole G A,← seed_Z c] at hb
  have hh := hb.comp _ (f := zoom ∘ chartZ c)
    (zoom_c.contDiffAt.comp _ (f := chartZ c) (seed_c c G A 19))
  exact Peak.adjustTime_c.contDiffAt.comp (seed G A)
    (f := fun x => (x,(h.e.direct (zoom (chartZ c x))).2))
    (contDiffAt_id.prodMk hh.snd)

lemma R_affine : Affine h.R₀ 1 1 := by
  have hv (G A : ℝ) : h.R₀ (seed G A) = G+A := by
    rw [R₀,seed_Z,h.ρ_face rfl rfl rfl]
    simp only [Center.profile,Settings.m,Settings.b,Settings.g]
    ring
  refine ⟨fun G A => ?_,fun G A => by rw [hv,hv];ring⟩
  have hf : ContDiffAt ℝ 8 h.ρ (pole G A) := h.ρ_c rfl rfl rfl
  rw [← seed_Z c G A] at hf
  exact (hf.of_le (by norm_num)).comp _ (f := chartZ c) (seed_c c G A 6)

lemma H_affine : Affine h.H₀ 0 (h.U tip) := by
  have hv (G A : ℝ) : h.H₀ (seed G A) = G*h.U tip := by
    rw [H₀,seed_Z,h.inward0,h.H₁_face rfl rfl rfl]
    simp only [Center.profile,Settings.g]
    ring
  refine ⟨fun G A => ?_,fun G A => by rw [hv,hv];ring⟩
  have hf : ContDiffAt ℝ 7 h.H₁ (pole G A) := h.H₁_c rfl rfl rfl
  rw [← h.inward0 G A,← seed_Z c] at hf
  have hu := h.inward_c G A
  rw [← seed_Z c] at hu
  exact (hf.of_le (by norm_num)).comp _ (f := h.inward ∘ chartZ c)
    ((hu.of_le (by norm_num)).comp _ (f := chartZ c) (seed_c c G A 6))

end Pair
end CrossZero.UpperArc.Corner
