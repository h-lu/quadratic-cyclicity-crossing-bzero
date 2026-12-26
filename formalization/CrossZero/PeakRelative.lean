module

public import CrossZero.PeakFar

@[expose] public section

/-! Relative errors under reflection in the dominant slow coordinate.
The slowRay identity only needs to hold near the limiting parameter. -/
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


lemma ray_limit {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {A : ι → E} {q : E} {D : E × ℝ → ℝ} {C : ℝ → ℝ}
    (hA : Tendsto A F (𝓝 q)) (hρ : Tendsto ρ F (𝓝 r)) (hp : ∀ᶠ i in F, 0 < ρ i)
    (hd : ContDiffAt ℝ 2 D (q,r)) (hz : ∀ x, D (x,0) = 0)
    (hc : ContinuousAt C r) (hf : ∀ᶠ t in 𝓝 r, D (q,t) = t*C t) :
    Tendsto (fun i => D (A i,ρ i)/ρ i) F (𝓝 (C r)) := by
  by_cases hr : r = 0
  · subst r
    have hv := (Fiber.divide_smooth_zero (n := 0) hd).continuousAt
    have hh : Tendsto (fun t => Fiber.divide D (q,t)) (𝓝[≠] (0:ℝ)) (𝓝 (C 0)) := by
      apply (hc.tendsto.mono_left nhdsWithin_le_nhds).congr'
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds hf,self_mem_nhdsWithin] with t ht hn
      have hn' : t ≠ 0 := hn
      simp [Fiber.divide,hn',ht,hz]
    have he := tendsto_nhds_unique ((hv.comp (f := fun t => (q,t))
      (continuousAt_const.prodMk continuousAt_id)).tendsto.mono_left nhdsWithin_le_nhds) hh
    rw [← he]
    apply (hv.tendsto.comp (hA.prodMk_nhds hρ)).congr'
    filter_upwards [hp] with i hi
    simp [Fiber.divide,hi.ne',hz]
  have hh := (hd.continuousAt.tendsto.comp (hA.prodMk_nhds hρ)).div hρ hr
  rw [hf.self_of_nhds,mul_div_cancel_left₀ _ hr] at hh
  exact hh

structure Dominant (F : Filter ι) (Z : ι → Zoom) (ρ : ι → ℝ) (p : Settings) (β : ℝ)
    : Prop extends Ratios F Z ρ p 0 β where
  normalize : ∀ᶠ i in F, (Z i).2.1.b = ρ i

def slowRay (p : Settings) : Zoom := (0,((p.m,0),(p.k,1),(p.g,0)),0)

namespace Dominant
variable (s : Dominant F Z ρ p β)
include s

lemma axis : p.a = 0 := s.base.trans (zero_mul _)

lemma ray_t :
    Tendsto (fun i => untwist (Z i) (ρ i)) F (𝓝 (slowRay p)) := by
  have hm : Tendsto (fun i => (Z i).2.1.m) F (𝓝 p.m) :=
    continuousAt_snd.fst.fst.fst.tendsto.comp s.lim
  have hk : Tendsto (fun i => (Z i).2.1.k) F (𝓝 p.k) :=
    continuousAt_snd.fst.snd.fst.fst.tendsto.comp s.lim
  have hg : Tendsto (fun i => (Z i).2.1.g) F (𝓝 p.g) :=
    continuousAt_snd.fst.snd.snd.fst.tendsto.comp s.lim
  have hβ : Tendsto (fun i => (Z i).2.1.b/ρ i) F (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [s.normalize,s.positive] with i he hp
    rw [he,div_self hp.ne']
  exact (continuousAt_fst.tendsto.comp s.lim).prodMk_nhds
    (((hm.prodMk_nhds s.tilt).prodMk_nhds ((hk.prodMk_nhds hβ).prodMk_nhds
      (hg.prodMk_nhds s.small))).prodMk_nhds (continuousAt_snd.snd.tendsto.comp s.lim))

lemma ray_eq [NeBot F] : twist (slowRay p) β = (0,p,0) :=
  tendsto_nhds_unique (((twist_c (n := 1)).continuous.tendsto (slowRay p,β)).comp
    (s.ray_t.prodMk_nhds s.scale)) (s.lim.congr' (s.positive.mono fun i hi =>
      (twist_cancel (Z i) hi.ne').symm))

lemma zoom_t : Tendsto (fun i => zoom (Z i)) F (𝓝 (ref p.a,0)) :=
  s.point_limit.prodMk_nhds (continuousAt_snd.snd.tendsto.comp s.lim)

lemma relative [NeBot F] {D : Family → ℝ} (h : ContDiffAt ℝ 2 D (ref p.a,0)) :
    Tendsto (fun i => (D (swap (zoom (Z i))) - D (zoom (Z i)))/ρ i) F (𝓝 0) := by
  let L (x : Zoom × ℝ) := zoom (twist x.1 x.2)
  let H (x : Zoom × ℝ) := D (swap (L x))-D (L x)
  have hl : ContDiffAt ℝ 2 L (slowRay p,β) :=
    zoom_c.contDiffAt.comp _ (f := fun x : Zoom × ℝ => twist x.1 x.2) twist_c.contDiffAt
  have he : L (slowRay p,β) = (ref p.a,0) := by dsimp only [L];rw [s.ray_eq,Shot.zoom0 s.drift s.force]
  have hf (t : ℝ) : swap (L (slowRay p,t)) = L (slowRay p,t) := by
    simp [L,slowRay,zoom,twist,swap,Settings.flip,Settings.stretch,Settings.m,Settings.a,Settings.k,Settings.b,Settings.g,Settings.δ]
  have hh : ContDiffAt ℝ 2 H (slowRay p,β) := by
    rw [← he] at h
    have hu : ContDiffAt ℝ 2 D (swap (L (slowRay p,β))) := by rw [hf];exact h
    exact (hu.comp _ (f := swap ∘ L) (swap_c.contDiffAt.comp _ hl)).sub (h.comp _ hl)
  have hz (x : Zoom) : H (x,0) = 0 := by
    simp only [H,L,← revZ_zoom,twist_zero,sub_self]
  have ht := ray_limit s.ray_t s.scale s.positive hh hz (C := fun _ => 0) continuousAt_const
    (Eventually.of_forall fun t => by simp [H,hf])
  apply ht.congr'
  filter_upwards [s.positive] with i hi
  simp only [H,L,twist_cancel _ hi.ne']

end Dominant
end CrossZero.UpperArc.Peak
