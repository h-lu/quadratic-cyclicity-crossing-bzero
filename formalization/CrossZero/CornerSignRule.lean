module

public import CrossZero.CornerQuotientTest

@[expose] public section

/-! Uniform physical transfer of the three scalar sign implications. -/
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
variable {q : Signal} {R : Signal → ℝ} {n : ℕ}

def SignRule : Prop :=
  ∀ G A, ∀ᶠ q in 𝓝 (ref G A), h.Solves q.2 q.1 → h.valid (viewZ c q) → h.Signs q

theorem of_signs (hs : h.SignRule) : h.Bounded := by
  intro ι F _ G A Y hy
  obtain ⟨M,hm,hp⟩ := h.solve hy
  let Q := fun i => (M i,Y i)
  have ht : Tendsto Q F (𝓝 (ref G A)) := hm.prodMk_nhds hy.1
  have hu : Tendsto (fun x : ι × ℝ => run (Q x.1) x.2) (Peak.Inside F) (𝓝 (ref G A)) :=
    ((run_c (n := 1)).continuous.tendsto (ref G A,0)).comp
      (((ht.comp tendsto_fst).prodMk_nhds tendsto_snd).mono_left Peak.inside_le)
  refine ⟨fun i => h.R₀ (Y i),fun i => along h.F₁ (Q i),fun i => along h.T (Q i),?_⟩
  filter_upwards [tendsto_fst.eventually hp,hu.eventually (h.compare_test G A),
    hu.eventually (hs G A)] with x hv ht hs hx
  have hh := hv.time x.2
  exact ht hh hx (hs hh hx)

end Pair

theorem by_signs (hs : ∀ {K : Set BasePoint} {b : Chart K (8+1)} {W : Weight b (0+1)}
    {c v : ℝ}, ∀ h : Pair W c v, h.SignRule) : UniformUpper :=
  upper drift (direction fun g => g.of_signs (hs g))

end CrossZero.UpperArc.Corner
