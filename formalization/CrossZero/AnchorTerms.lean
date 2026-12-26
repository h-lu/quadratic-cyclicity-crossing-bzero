module

public import CrossZero.AnchorPowers

@[expose] public section

/-! Both coefficients of the reduced stationarity equation have
strict positive limits on the full ordinary interval. -/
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

namespace Approach

lemma weight (e : Approach F Z p) (f : Shot w c v p.a J) (ho : Ordinary p (pos (-p.a))) :
    ∃ L > 0, Tendsto (f.reduced ∘ Z) F (𝓝 L) := by
  have hp := (ordinary_iff _ _).mp ho
  have he : 0 < leading (p,pos (-p.a)) := by
    simp only [leading,e.mass,one_mul];exact hp.2 _ le_rfl
  have hh := (Shot.current_c e.drift e.force f).continuousAt.tendsto.comp e.lim
  rw [((power_zero_near e.drift e.force f).self_of_nhds rfl).2,
    end_value e.drift e.force f] at hh
  exact ⟨_,he,hh⟩

variable [NeBot F] (e : Approach F Z (face β))
include e

lemma terms (f : Shot w c v 1 J) (g : Shot w c v (-1) J) (hb : β ∈ domain) :
    ∃ A > 0, ∃ B > 0, Tendsto (peakTerm f g ∘ Z) F (𝓝 A) ∧
      Tendsto (powerTerm f g ∘ Z) F (𝓝 B) := by
  obtain ⟨L,hL,h₁⟩ := e.weight f (regular_left hb.2)
  have he : pos (-(face β).flip.a) = uR := by rw [Settings.flip_a,neg_neg];rfl
  obtain ⟨R,hR,h₂⟩ := e.flip.weight g (he.symm ▸ regular_right hb.1)
  have ht := ((e.W_limit f g).mul h₂).mul h₁
  have hf := f.U_c.continuousAt.tendsto.comp e.coord
  have hg := (Shot.unit_c (p := (face β).flip) (by simp [face,bounded,Settings.δ]) rfl g
    ).continuousAt.tendsto.comp e.flip.lim
  have hv := (hf.mul h₂).sub (((e.quotient_limit f g).mul hg).mul h₁)
  rw [zero_mul,zero_mul,_root_.sub_zero] at hv
  exact ⟨_,mul_pos (mul_pos (add_pos R_pos L_pos) hR) hL,_,mul_pos f.Up hR,ht,hv⟩

lemma term_bounds (f : Shot w c v 1 J) (g : Shot w c v (-1) J) (hb : β ∈ domain) :
    ∀ᶠ i in F, 0 < peakTerm f g (Z i) ∧ 0 < powerTerm f g (Z i) ∧
      c*(Z i).1*powerTerm f g (Z i) < peakTerm f g (Z i) ∧
      c*(Z i).1*peakTerm f g (Z i) < powerTerm f g (Z i) := by
  obtain ⟨A,hA,B,hB,h₁,h₂⟩ := e.terms f g hb
  have hh : Tendsto (fun i => c*(Z i).1) F (𝓝 0) := by simpa using e.lim.fst_nhds.const_mul c
  exact (h₁.eventually (lt_mem_nhds hA)).and ((h₂.eventually (lt_mem_nhds hB)).and
    (((hh.mul h₂).eventually_lt h₁ (by rwa [zero_mul])).and
      ((hh.mul h₁).eventually_lt h₂ (by rwa [zero_mul]))))

end Approach
end CrossZero.Cusp.Anchor
