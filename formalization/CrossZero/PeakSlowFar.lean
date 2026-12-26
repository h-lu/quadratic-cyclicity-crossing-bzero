module

public import CrossZero.PeakOuterFar

@[expose] public section

/-! Relative convergence of the two true slope actions on the
strict large-scale locus. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Peak
open Horizontal Saddle
variable {a c v : ℝ} {M : ℝ} {J N : ℕ}
  {b : Chart (outer M) (8+1)} {w : Weight b (N+1)} {x : Family}
variable {p : Settings} {z : Zoom}

open Center
variable {G A k T : ℝ}

variable {ι : Type*} {F : Filter ι} {X : ι → Data}
variable {f : Shot w c v a J} {g : Shot w c v (-a) J}

variable {Z : ι → Zoom}

variable {ρ : ι → ℝ} {j r : ℝ}

variable {i₀ : Shot w c v p.a J} {i₁ : Shot w c v (-p.a) J}

variable {β : ℝ} {Y R : ι → ℝ} {y : ℝ}


def FarLive (f : Shot w c v a J) (g : Shot w c v (-a) J) (z : Zoom) :=
  0 < z.1 ∧ 0 < z.2.1.m ∧ z.2.1.g = 1 ∧ Both f g (zoom z)

lemma FarLive.paths (h : FarLive f g z) :
    b.OpenPath c (z.1,z.2.1,leftY f z) ∧ b.OpenPath c (z.1,z.2.1.flip,rightY g z) := by
  obtain ⟨hr,hm,_,hh⟩ := h
  refine ⟨⟨hr,hm,hh.left.good.sign,?_⟩,⟨hr,hm,hh.right.good.sign,?_⟩⟩
  · rw [largeEntry_eq];exact hh.left.openAt
  · rw [largeEntry_eq]
    have hx := hh.right.openAt
    rw [← revZ_zoom] at hx
    rw [rightY,← revZ_zoom]
    exact hx

namespace Dominant
variable [NeBot F] (s : Dominant F Z ρ p β)
include s

lemma far_limit (hm : Match i₀ i₁) (h : Far p) (hM : Fits M p.a (-1))
    (hv : ∀ᶠ i in F, FarLive i₀ i₁ (Z i)) :
    Tendsto (fun i => originCost i₀ i₁ (Z i) (ρ i))
      F (𝓝 (-Real.pi/Real.sqrt (4-β^2))) := by
  obtain ⟨h₁,h₂,_⟩ := s.feet hm
  let L (i : ι) := atTime (Z i) (leftY i₀ (Z i))
  let R (i : ι) := atTime (revZ (Z i)) (rightY i₁ (Z i))
  have hl : Tendsto L F (𝓝 (0,p,1)) :=
    s.lim.fst_nhds.prodMk_nhds (s.lim.snd_nhds.fst_nhds.prodMk_nhds h₁)
  have hr : Tendsto R F (𝓝 (0,p.flip,1)) := by
    have ht := (revZ_c (s := 1)).continuous.continuousAt.tendsto.comp s.lim
    exact ht.fst_nhds.prodMk_nhds (ht.snd_nhds.fst_nhds.prodMk_nhds h₂)
  obtain ⟨A,_,ha⟩ := (i₀.far_data hM s.force h).2.2
  obtain ⟨B,_,hb⟩ := (Shot.far_data (p := p.flip) i₁ hM.neg s.force h.flip).2.2
  have ht := (s.angle_limit hm h hM).add (s.correction_limit hm)
  rw [add_zero] at ht
  have h₅ := s.small.abs.const_mul (A+B)
  rw [abs_zero,mul_zero] at h₅
  apply tendsto_error ht h₅
  filter_upwards [hl.eventually ha,hr.eventually hb,hv] with i hi hj hv'
  obtain ⟨h₆,h₇,h₈,hh⟩ := hv'
  have hl' := (hi ⟨h₆,h₇,hh.left.good.sign,h₈⟩).slope
  have hr' := (hj ⟨h₆,h₇,hh.right.good.sign,h₈⟩).slope
  let S := w.adjustedSlope c v
  let T := w.largeSlope c (fixedV v)
  change |S (R i)-T (R i)| ≤ B*|-(Z i).2.1.δ| at hr'
  change |S (L i)-T (L i)| ≤ A*|(Z i).2.1.δ| at hl'
  rw [abs_neg] at hr'
  have he : costDiff i₀ i₁ (Z i)-correction i₀ i₁ (Z i) = S (R i)-S (L i) :=
    (w.subtract w c (Z i).1 v (Z i).2.1 hh.left.good.sign hh.right.good.sign).2
  rw [costDiff_eq,← add_div,← sub_div,abs_div,abs_div,← mul_div_assoc,add_mul]
  change |costDiff i₀ i₁ (Z i) - (T (R i)-T (L i)+correction i₀ i₁ (Z i))| / |ρ i| ≤ _
  rw [show costDiff i₀ i₁ (Z i) - (T (R i)-T (L i)+correction i₀ i₁ (Z i)) =
      (S (R i)-T (R i))-(S (L i)-T (L i)) by linear_combination he]
  exact div_le_div_of_nonneg_right ((abs_sub _ _).trans
    ((add_le_add hr' hl').trans_eq (add_comm ..))) (abs_nonneg _)

lemma far_restrict (hm : Match i₀ i₁) (h₀ : p.m = 0)
    (hv : ∀ᶠ i in F, FarLive i₀ i₁ (Z i)) : p.b^2 ≤ 4*p.g := by
  obtain ⟨h₁,h₂,_⟩ := s.feet hm
  exact Chart.large_restrict (b := b) (d := b) (c := c) s.lim.fst_nhds
    s.lim.snd_nhds.fst_nhds h₁ h₂ (hv.mono fun _ h => h.paths.1)
    (hv.mono fun _ h => h.paths.2) h₀

end Dominant
end CrossZero.UpperArc.Peak
