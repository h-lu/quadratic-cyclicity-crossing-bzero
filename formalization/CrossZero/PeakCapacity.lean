module

public import CrossZero.PeakTranslate

@[expose] public section

/-! Relative limits for both the reduced reciprocal and its product
with the entrance height. They hold also at a limiting obstruction. -/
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


def capacity (w : Weight b (N+1)) (c v : ℝ) (z : Zoom) :=
  z.2.2 * w.reduced c (fixedV v) z

lemma Shot.reduced_near (hd : p.δ = 0) (hk : p.k = -1) (j : Shot w c v p.a J)
    (hy : 0 ≤ y) :
    ContDiffAt ℝ 8 (w.reduced c (fixedV v)) (0,p,y) := by
  have he : Exit b c (atLimit p.a p.k) := by rw [hk];exact j.exit
  have hn : 0 < w.normValue c (atLimit p.a p.k) := by rw [hk];exact j.norm
  exact w.reduced_c (Nat.succ_pos _) hd he hn hy j.level.1 contDiffAt_const

lemma Shot.capacity_near (hd : p.δ = 0) (hk : p.k = -1) (j : Shot w c v p.a J)
    (hy : 0 ≤ y) :
    ContDiffAt ℝ 8 (capacity w c v) (0,p,y) :=
  contDiffAt_snd.snd.mul (Shot.reduced_near hd hk j hy)

namespace Dominant
variable [NeBot F] (s : Dominant F Z ρ p β)
include s

lemma reduced_ratio (i₀ : Shot w c v p.a J) (i₁ : Shot w c v (-p.a) J)
    (hy : 0 ≤ y) (hY : Tendsto Y F (𝓝 y))
    (hR : Tendsto (fun i => (R i-Y i)/ρ i) F (𝓝 0)) :
    Tendsto (fun i => (w.reduced c (fixedV v) (atTime (revZ (Z i)) (R i)) -
      w.reduced c (fixedV v) (atTime (Z i) (Y i)))/ρ i) F (𝓝 (2*p.m*y)) := by
  apply s.translate hY hR ((Shot.reduced_near s.drift s.force i₀ hy).of_le (by norm_num))
    ((Shot.reduced_near (p := p.flip) (by simp [s.drift]) s.force i₁ hy).of_le (by norm_num))
    (C := fun _ => 2*p.m*y) continuousAt_const
  filter_upwards with t
  simp only [w.reduced_zero (Nat.succ_pos _),leading,Settings.flip_m,Settings.flip_b,Settings.flip_g]
  change (p.m*y)^2 - -t*(p.m*y) + p.g - ((p.m*y)^2-t*(p.m*y)+p.g) = _
  ring

lemma capacity_ratio (i₀ : Shot w c v p.a J) (i₁ : Shot w c v (-p.a) J)
    (hy : 0 ≤ y) (hY : Tendsto Y F (𝓝 y))
    (hR : Tendsto (fun i => (R i-Y i)/ρ i) F (𝓝 0)) :
    Tendsto (fun i => (capacity w c v (atTime (revZ (Z i)) (R i)) -
      capacity w c v (atTime (Z i) (Y i)))/ρ i) F (𝓝 (2*p.m*y^2)) := by
  apply s.translate hY hR ((Shot.capacity_near s.drift s.force i₀ hy).of_le (by norm_num))
    ((Shot.capacity_near (p := p.flip) (by simp [s.drift]) s.force i₁ hy).of_le (by norm_num))
    (C := fun _ => 2*p.m*y^2) continuousAt_const
  filter_upwards with t
  simp only [capacity,w.reduced_zero (Nat.succ_pos _),leading,Settings.flip_m,Settings.flip_b,
    Settings.flip_g]
  change y*((p.m*y)^2 - -t*(p.m*y) + p.g) - y*((p.m*y)^2-t*(p.m*y)+p.g) = _
  ring

lemma denominators (hm : Match i₀ i₁) :
    Tendsto (fun i => i₀.reduced (Z i)) F (𝓝 (leading (p,1))) ∧
    Tendsto (fun i => i₁.reduced (revZ (Z i))) F (𝓝 (leading (p.flip,1))) ∧
    Tendsto (fun i => (i₁.reduced (revZ (Z i))-i₀.reduced (Z i))/ρ i) F (𝓝 (2*p.m)) := by
  obtain ⟨h₁,h₂,h₃⟩ := s.feet hm
  have hl : Tendsto (fun i => i₀.Y (Z i)) F (𝓝 (0,p,1)) :=
    s.lim.fst_nhds.prodMk_nhds (s.lim.snd_nhds.fst_nhds.prodMk_nhds h₁)
  have hr : Tendsto (fun i => i₁.Y (revZ (Z i))) F (𝓝 (0,p.flip,1)) := by
    have ht := (revZ_c (s := 1)).continuous.continuousAt.tendsto.comp s.lim
    simp only [Shot.Y,revZ_zoom]
    exact ht.fst_nhds.prodMk_nhds (ht.snd_nhds.fst_nhds.prodMk_nhds h₂)
  have h₄ := (Shot.reduced_near s.drift s.force i₀ zero_le_one).continuousAt.tendsto.comp hl
  have h₅ := (Shot.reduced_near (p := p.flip) (by simp [s.drift]) s.force i₁
    zero_le_one).continuousAt.tendsto.comp hr
  rw [w.reduced_zero (Nat.succ_pos _)] at h₄ h₅
  refine ⟨h₄,h₅,?_⟩
  have h₆ := s.reduced_ratio i₀ i₁ zero_le_one h₁ h₃
  rw [mul_one] at h₆
  simp only [Shot.reduced,Shot.Y,revZ_zoom]
  exact h₆

end Dominant
end CrossZero.UpperArc.Peak
