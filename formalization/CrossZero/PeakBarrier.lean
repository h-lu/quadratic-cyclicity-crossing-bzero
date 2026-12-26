module

public import CrossZero.PeakSegment

@[expose] public section

/-! From the positive gap of the two capacities, integration gives
a signed bound and a logarithmic barrier for the smaller capacity. -/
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

variable {β : ℝ} {Y R : ι → ℝ} {y : ℝ}


def normalizedCost (f : Shot w c v a J) (g : Shot w c v (-a) J) (z : Zoom) (u t : ℝ) :=
  (g.costAt (revZ z) t - f.costAt z t)/u

def originCost (f : Shot w c v a J) (g : Shot w c v (-a) J) (z : Zoom) (u : ℝ) :=
  normalizedCost f g z u 0

lemma origin_formula (f : Shot w c v a J) (g : Shot w c v (-a) J) (z : Zoom) (u : ℝ) :
    originCost f g z u =
      (g.slopeAction (scaleD c z) (swap (zoom z)) - f.slopeAction (scaleD c z) (zoom z))/u := by
  rw [originCost,normalizedCost,Shot.costAt_zero,Shot.costAt_zero,revZ_zoom]
  rfl

lemma gradient_bound {A B H K u : ℝ} (ha : 0 < A) (hb : 0 < B) (hu : 0 < u)
    (hk : 0 < K) (hg : u < B-A) (hc : H*B < K) :
    0 ≤ (-1/B- -1/A)/u ∧ 0 ≤ K*((-1/B- -1/A)/u)-H/A := by
  have he : (-1/B- -1/A)/u = (B-A)/(A*B*u) := by field_simp;ring
  rw [he,sub_nonneg]
  refine ⟨div_nonneg (hu.trans hg).le (by positivity),?_⟩
  have h₁ := mul_lt_mul_of_pos_right hc hu
  have h₂ := mul_lt_mul_of_pos_left hg hk
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  field_simp
  linarith

lemma barrier {B d l : ℝ} (hd : 0 < d) (hB : 0 < B) (hl : 0 ≤ l)
    (h : ∀ t ∈ Icc 0 l, f.Segment z t ∧ g.Segment (revZ z) t ∧
      d < g.capAt (revZ z) t - f.capAt z t ∧
      Shot.capSlope w c v (f.moved z t) * g.capAt (revZ z) t < B) :
    originCost f g z d ≤ normalizedCost f g z d l ∧
      B*originCost f g z d - Real.log (f.capAt z 0) ≤
        B*normalizedCost f g z d l - Real.log (f.capAt z l) := by
  have hm : MonotoneOn (normalizedCost f g z d) (Icc 0 l) := by
    apply closed_monotone
    intro t ht
    obtain ⟨⟨h₁,h₂,_⟩,⟨h₃,h₄,_⟩,hg,hc⟩ := h t ht
    exact ⟨_,(h₄.sub h₂).div_const d,(gradient_bound h₁ h₃ hd hB hg hc).1⟩
  have hn : MonotoneOn (fun t => B*normalizedCost f g z d t - Real.log (f.capAt z t))
      (Icc 0 l) := by
    apply closed_monotone
    intro t ht
    obtain ⟨⟨h₁,h₂,h₅⟩,⟨h₃,h₄,_⟩,hg,hc⟩ := h t ht
    exact ⟨_,(((h₄.sub h₂).div_const d).const_mul B).sub (h₅.log h₁.ne'),
      (gradient_bound h₁ h₃ hd hB hg hc).2⟩
  exact ⟨hm (left_mem_Icc.mpr hl) (right_mem_Icc.mpr hl) hl,
    hn (left_mem_Icc.mpr hl) (right_mem_Icc.mpr hl) hl⟩

namespace Dominant
variable [NeBot F] (s : Dominant F Z ρ p β)
include s

lemma sweep (hm : Match i₀ i₁) (h₀ : p.m = 1) {l : ℝ} (hl : 0 ≤ l)
    (hv : ∀ᶠ i in F, 0 < (Z i).1 ∧ Both i₀ i₁ (zoom (Z i))) :
    ∃ B > 0, ∀ᶠ i in F, originCost i₀ i₁ (Z i) (ρ i) ≤ normalizedCost i₀ i₁ (Z i) (ρ i) l ∧
      B*originCost i₀ i₁ (Z i) (ρ i) - Real.log (i₀.capAt (Z i) 0) ≤
        B*normalizedCost i₀ i₁ (Z i) (ρ i) l - Real.log (i₀.capAt (Z i) l) := by
  obtain ⟨B,hB,hb⟩ := ((eventually_gt_atTop (0:ℝ)).and (s.cap_bound i₀ i₁ l)).exists
  have hr : Tendsto (fun i => revZ (Z i)) F (𝓝 (0,p.flip,0)) :=
    (revZ_c (s := 1)).continuous.continuousAt.tendsto.comp s.lim
  refine ⟨B,hB,?_⟩
  filter_upwards [hv,hb,s.positive,s.cap_gap hm h₀ l,i₀.segment s.drift s.force s.lim l,
    Shot.segment (p := p.flip) i₁ (by simp [s.drift]) s.force hr l] with i hh hu hp hg ha hc
  exact barrier hp hB hl fun t ht => ⟨ha t ht hh.1 hh.2.left,hc t ht hh.1
    (by rw [revZ_zoom];exact hh.2.right),hg t ht,hu t ht⟩

end Dominant
end CrossZero.UpperArc.Peak
