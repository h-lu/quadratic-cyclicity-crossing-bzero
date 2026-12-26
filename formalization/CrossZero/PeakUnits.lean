module

public import CrossZero.PeakScaledMixed

@[expose] public section

/-! Smooth controls for the two units and for the divided
differences, also when the limiting tilt vanishes. -/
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

namespace Ratios
variable (s : Ratios F Z ρ p j r)
include s

lemma powers (f : Shot w c v p.a J) (g : Shot w c v (-p.a) J) :
    Lift F 2 (fun i t => f.powZ (atTime (Z i) t)) 0 ∧
    Lift F 2 (fun i t => g.powZ (revZ (atTime (Z i) t))) 0 := by
  have h₁ := Shot.powZ_c s.drift s.force f
  have h₂ := Shot.powZ_c (p := p.flip) (by simp [s.drift]) s.force g
  have he := h₂.comp ((0:ℝ),p,(0:ℝ)) (f := revZ) revZ_c.contDiffAt
  have hx := lift_time (z := (0,p,0)) (P := f.powZ) s.lim (h₁.of_le (by norm_num))
  have hy := lift_time (z := (0,p,0)) (P := g.powZ ∘ revZ) s.lim (he.of_le (by norm_num))
  simp only [atTime,Function.comp_apply,Shot.powZ,revZ_zoom,Shot.zoom0 s.drift s.force,
    swap,flip_ref,(Frame.weight_c f.order).2,(Frame.weight_c g.order).2] at hx hy ⊢
  exact ⟨hx,hy⟩

lemma units (f : Shot w c v p.a J) (g : Shot w c v (-p.a) J) :
    Lift F 2 (fun i t => coeffR f g (atTime (Z i) t)) (g.U (ref (-p.a),0)) ∧
    Lift F 2 (fun i t => coeffL f g (atTime (Z i) t)) (f.U (ref p.a,0)) := by
  obtain ⟨h₁,h₂,_⟩ := coeffs_c s.drift s.force f g
  have hx := lift_time (z := (0,p,0)) (P := coeffR f g) s.lim (h₁.of_le (by norm_num))
  have hy := lift_time (z := (0,p,0)) (P := coeffL f g) s.lim (h₂.of_le (by norm_num))
  have hu : coeffR f g (atTime (0,p,0) 0) = g.U (ref (-p.a),0) := by
    simp [coeffR,atTime,scaleD,Shot.unit,revZ_zoom,Shot.zoom0 s.drift s.force,swap]
  have hv : coeffL f g (atTime (0,p,0) 0) = f.U (ref p.a,0) := by
    simp [coeffL,atTime,scaleD,Shot.unit,Shot.zoom0 s.drift s.force]
  exact ⟨hu ▸ hx,hv ▸ hy⟩

lemma div_pow [NeBot F] (h : Match i₀ i₁) :
    Divided F Z ρ (fun z => i₁.powZ (revZ z)-i₀.powZ z) := by
  have h₁ := Shot.powZ_c s.drift s.force i₀
  have h₂ := Shot.powZ_c (p := p.flip) (by simp [s.drift]) s.force i₁
  have he := h₂.comp ((0:ℝ),p,(0:ℝ)) (f := revZ) revZ_c.contDiffAt
  apply s.divide ((he.sub h₁).of_le (by norm_num))
  intro ha z hz
  change i₁.powZ (revZ z)-i₀.powZ z = 0
  rw [hz,h.pow_eq ha,sub_self]

lemma div_units [NeBot F] (h : Match i₀ i₁) :
    Divided F Z ρ (fun z => coeffR i₀ i₁ z-coeffL i₀ i₁ z) := by
  obtain ⟨h₁,h₂,_⟩ := coeffs_c s.drift s.force i₀ i₁
  exact s.divide (h₁.sub h₂) (fun ha _ hz => sub_eq_zero.mpr (h.equal ha hz).2.2.1)

end Ratios
end CrossZero.UpperArc.Peak
