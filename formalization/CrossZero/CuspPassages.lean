module

public import CrossZero.CuspPhysical

@[expose] public section

/-! In the uniqueness assertion it suffices to require existence of
the two first hits, exactly as in the shooting equations of §2.3.
A closed high shot forces the additional transversality and clearance
used in the local analytic construction. -/
noncomputable section
open Set Filter Topology Metric
namespace CrossZero
namespace Cusp
open Mixed

def PassageEquations (p : Params) (χ : ℝ → ℝ) (d z : ℝ) :=
  p.regular (χ z) ∧ p.passes (χ z) ∧
    (p.FL ∘ χ) z - (p.FR ∘ χ) z = 0 ∧
    chartD p d χ z = 0 ∧ deriv (chartD p d χ) z = 0

theorem passage_iff :
    ∀ᶠ p : Params in 𝓝 0, ∀ (χ : ℝ → ℝ) (d z : ℝ), 64 < χ z → 0 < d →
      (∀ᶠ t in 𝓝 z, 0 < deriv χ t) →
      (PassageEquations p χ d z ↔ Triple p (χ z)) := by
  filter_upwards [Params.high_open] with p hp χ d z hQ hd hc
  rw [triple_coordinate hd hc]
  exact ⟨fun ⟨hr,ht,he,h⟩ => ⟨hp _ hQ ⟨hr,ht,he⟩,he,h⟩,
    fun ⟨ho,h⟩ => ⟨ho.1,ho.passes,h⟩⟩

end Cusp

open Cusp Mixed

/-- One choice of cutoffs works for all regular height coordinates,
all positive scales and all actual cycles of order at least three. -/
theorem theorem21_passages :
    ∃ ε > 0, ∃ M ≥ (256:ℝ), ∃ g : Space → Space, Approaches g ∧
      ∀ᶠ x in 𝓝 (0:Space), bound x.1 x.2.1 x.2.2 = 3 →
        AnalyticAt ℝ g x ∧ Cycle x (g x) ∧
        (∀ w, Physical ε M x w ↔ w = imageAt x (g x)) ∧
        ∀ (b δ : ℝ) (χ : ℝ → ℝ) (d z : ℝ), 0 < d →
          (∀ᶠ t in 𝓝 z, 0 < deriv χ t) →
          (‖chosen x b δ‖ < ε ∧ M < χ z ∧ PassageEquations (chosen x b δ) χ d z ↔
            (b,δ,χ z) = g x) := by
  obtain ⟨ε,hε,M,hM,g,hg,h⟩ := theorem21_orbits
  obtain ⟨r,hr,hp⟩ := Metric.mem_nhds_iff.mp passage_iff
  have hs := lt_min hε hr
  refine ⟨min ε r,hs,M,hM,g,hg,?_⟩
  filter_upwards [h,hg _ hs] with x hx hn ht
  obtain ⟨hy,hu,ha,hc,hw⟩ := hx ht
  have hsmall : ‖chosen x (g x).1 (g x).2.1‖ < min ε r := (hn ht).1
  refine ⟨ha,hc,fun w => ⟨fun hl => (hw w).mp
    ⟨(lt_min_iff.mp hl.1).1,hl.2⟩,?_⟩,?_⟩
  · rintro rfl
    exact hc.actual ⟨hsmall,hy.2⟩
  intro b δ χ d z hd hz
  have he (h₁ : ‖chosen x b δ‖ < min ε r) (h₂ : M < χ z) :
      PassageEquations (chosen x b δ) χ d z ↔ Triple (chosen x b δ) (χ z) :=
    hp (a := chosen x b δ) (by rw [mem_ball,dist_zero_right]; exact (lt_min_iff.mp h₁).2)
      χ d z ((show 64 < M by linarith).trans h₂) hd hz
  refine ⟨fun ⟨h₁,h₂,h₃⟩ => hu (b,δ,χ z)
    ⟨(lt_min_iff.mp h₁).1,h₂,(he h₁ h₂).mp h₃⟩,fun eq => ?_⟩
  rw [← eq] at hy hsmall
  exact ⟨hsmall,hy.2.1,(he hsmall hy.2.1).mpr hy.2.2⟩

end CrossZero
