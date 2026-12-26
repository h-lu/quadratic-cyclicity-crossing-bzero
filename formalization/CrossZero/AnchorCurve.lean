module

public import CrossZero.AnchorDerivative

@[expose] public section

/-! Solve D = 0 at every time in the band, then identify the resulting
single-valued function with the ordinary local implicit functions. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Cusp.Anchor
open Horizontal UpperArc UpperArc.Peak
open Transition (uL uR L_pos R_pos μ)
variable {β γ h s t l u δ ε M : ℝ} {p : Settings} {z : Zoom}
  {ι : Type*} {F : Filter ι} {Z : ι → Zoom} {T H B D : ι → ℝ}
variable {B₀ : ℝ} {N J : ℕ} {b : Chart (outer B₀) (8+1)} {w : Weight b (N+1)}
  {c v a : ℝ} {f : Shot w c v 1 J} {g : Shot w c v (-1) J}
open Mixed
variable {σ : Space → ℝ} {x : Plane} {n : ℕ}
variable {η : ℝ → ℝ}

namespace Rectangle
variable (r : Rectangle f g σ h l u ε M n)
include r

lemma vertical (ht : t ∈ band n h) :
    ∃ β ∈ Ioo l u, eqD f σ h (t,β) = 0 ∧ ∀ γ ∈ Icc l u, eqD f σ h (t,γ) = 0 → γ = β := by
  have hc : ContinuousOn (fun y => eqD f σ h (t,y)) (Icc l u) := by
    intro y hy
    exact (((r.inside (t,y) ⟨ht,hy⟩).1.eqD_c.continuousAt.comp
      (f := fun z => (t,z)) (by fun_prop))).continuousWithinAt
  have hm : StrictAntiOn (fun y => eqD f σ h (t,y)) (Icc l u) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hc
    rw [interior_Icc]
    exact fun y hy => (r.inside (t,y) ⟨ht,Ioo_subset_Icc_self hy⟩).1.decreasing
  obtain ⟨ha,hb⟩ := r.sides t ht
  obtain ⟨β,hβ,hz⟩ := intermediate_value_Icc' r.width.le hc
    (show (0:ℝ) ∈ Icc (eqD f σ h (t,u)) (eqD f σ h (t,l)) from ⟨hb.le,ha.le⟩)
  refine ⟨β,⟨hβ.1.lt_of_ne ?_,hβ.2.lt_of_ne ?_⟩,hz,
    fun _ hg he => hm.injOn hg hβ (he.trans hz.symm)⟩
  · rintro rfl; exact ha.ne' hz
  rintro rfl; exact hb.ne hz

lemma local_curve (ht : t ∈ band n h) (hb : β ∈ Ioo l u) (he : eqD f σ h (t,β) = 0) :
    ∃ ρ : ℝ → ℝ, ρ t = β ∧ DifferentiableAt ℝ ρ t ∧
      ∀ᶠ s in 𝓝 t, ρ s ∈ Icc l u ∧ eqD f σ h (s,ρ s) = 0 := by
  have e := (r.inside (t,β) ⟨ht,Ioo_subset_Icc_self hb⟩).1
  have hd := e.decreasing.ne
  obtain ⟨ρ,h₀,h₁,h₂,_⟩ := Saddle.implicit_finite (n := 1) le_rfl e.eqD_c he
    (differentiableAt_of_deriv_ne_zero hd).hasDerivAt hd
  have hi := h₁.continuousAt.tendsto
  rw [h₀] at hi
  exact ⟨ρ,h₀,h₁.differentiableAt one_ne_zero,(hi.eventually
    (Icc_mem_nhds hb.1 hb.2)).and h₂⟩

end Rectangle

structure Curve (f : Shot w c v 1 J) (σ : Space → ℝ) (h l u : ℝ) (n : ℕ)
    (η : ℝ → ℝ) : Prop where
  point : ∀ t ∈ band n h, η t ∈ Ioo l u ∧ eqD f σ h (t,η t) = 0
  unique : ∀ t ∈ band n h, ∀ γ ∈ Icc l u, eqD f σ h (t,γ) = 0 → γ = η t
  cont : ContinuousOn η (band n h)
  smooth : ∀ t ∈ Ioo (h^3) (last n h), DifferentiableAt ℝ η t

lemma Rectangle.curve (r : Rectangle f g σ h l u ε M n) : ∃ η, Curve f σ h l u n η := by
  classical
  choose! η hi he hu using (fun t ht => r.vertical (t := t) ht)
  have hl (t : ℝ) (ht : t ∈ band n h) : ∃ ρ : ℝ → ℝ, ρ t = η t ∧
      DifferentiableAt ℝ ρ t ∧ ρ =ᶠ[𝓝[band n h] t] η := by
    obtain ⟨ρ,h₀,h₁,h₂⟩ := r.local_curve ht (hi t ht) (he t ht)
    refine ⟨ρ,h₀,h₁,?_⟩
    filter_upwards [self_mem_nhdsWithin,h₂.filter_mono nhdsWithin_le_nhds] with s hs hs'
    exact hu _ hs _ hs'.1 hs'.2
  refine ⟨η,fun t ht => ⟨hi t ht,he t ht⟩,hu,?_,?_⟩
  · intro t ht
    obtain ⟨ρ,h₀,h₁,h₂⟩ := hl t ht
    exact h₁.continuousAt.continuousWithinAt.congr_of_eventuallyEq h₂.symm h₀.symm
  intro t ht
  obtain ⟨ρ,_,h₁,h₂⟩ := hl t (Ioo_subset_Icc_self ht)
  rw [band,nhdsWithin_eq_nhds.mpr (Icc_mem_nhds ht.1 ht.2 : band n h ∈ 𝓝 t)] at h₂
  exact h₁.congr_of_eventuallyEq h₂.symm

end CrossZero.Cusp.Anchor
