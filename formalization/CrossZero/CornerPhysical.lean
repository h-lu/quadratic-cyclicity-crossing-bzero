module

public import CrossZero.CornerBand

@[expose] public section

/-! Coverage at a given pair of true heights. The upper endpoint
can itself approach the moving boundary without restriction. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Corner
open Horizontal Fiber Saddle
variable {c s t u v a w κ y : ℝ} {p : Settings} {x : Family} {z : Zoom}

variable {K : Set BasePoint} {N : ℕ} {b : Chart K (8+1)}
  {W : Weight b (N+1)} {M : ℝ}
open Peak (atTime)

namespace Pair
variable (h : Pair W c v)
variable {ε l r β γ : ℝ} {ι : Type*} {F : Filter ι}
  {P : ι → Params} {Z : ι → Zoom} {H U X L : ι → ℝ}
open Escape

def Presents (z : Zoom) (ε T : ℝ) :=
  ∃ t ∈ h.range z ε, h.level z t = T

def Interval (z : Zoom) (ε x u : ℝ) :=
  ∃ l ∈ h.range z ε, ∃ t ∈ h.range z ε,
    h.level z l = u ∧ h.level z t = x ∧ l ≤ t

lemma escape_later (s : Escape F P H X 1 0) (hx : ∀ᶠ i in F, X i ≤ U i) :
    Escape F P H U 1 0 := by
  refine ⟨s.field,s.small,s.pos,s.tilt,s.force,tendsto_atTop.2 fun b => ?_⟩
  filter_upwards [s.height.eventually (eventually_ge_atTop b),hx] with i hi hu
  exact hi.trans (mul_le_mul_of_nonneg_left hu (sq_nonneg _))

lemma image (s : Escape F P H X 1 0) (hz : Peak.Represents F P H c Z)
    (he : 0 < ε) (hr : ∀ᶠ i in F, (P i).regular (X i)) :
    ∀ᶠ i in F, h.Presents (Z i) ε (X i) := by
  have ht : Tendsto (fun i => coord c H P i (clock H X i)) F (𝓝 tip) :=
    (s.chart c).prodMk_nhds s.clock_limit
  have hu : h.r.U tip < ε := by rw [show h.r.U tip = 0 from h.r.U0 _];exact he
  filter_upwards [ht.eventually h.hit,ht.eventually (h.r.U_c.continuous.continuousAt.eventually
    (gt_mem_nhds hu)),hz,s.pos,s.endpoint,hr] with i hi hv hj hp hh hr
  have hw := hi (div_pos hp h.scale) hh.1
  rw [level_eq P h.scale,hh.2,show (coord c H P i (clock H X i)).1.actual c = P i
    from physical_field h.scale hp (P i) 0] at hw
  obtain ⟨w,ha,hq,hl⟩ := hw hr
  rw [Presents,range]
  simp only [level,hj.2]
  exact ⟨w,⟨ha.2,hl.trans hv⟩,hq⟩

lemma covered (s : Escape F P H X 1 0) (hz : Peak.Represents F P H c Z)
    (ho : ∀ᶠ i in F, OpenSpan (P i) (X i) (U i)) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ᶠ i in F,
      h.Band (Z i) ε ∧ h.Interval (Z i) ε (X i) (U i) ∧ UpperArc.field c (Z i) = P i := by
  have hh := hz.laws h.scale s.pos
  have ht : Tendsto (fun i => (zoom (Z i)).1) F (𝓝 origin) :=
    (s.chart c).congr' (hz.mono fun _ hi => hi.2.symm)
  have sy := escape_later s (ho.mono fun _ hi => hi.1)
  filter_upwards [h.bands ht (hh.mono fun _ hi => ⟨hi.1,hi.2.1⟩),self_mem_nhdsWithin] with ε hb he
  filter_upwards [hb,h.image s hz he (ho.mono fun _ hi => hi.left.1),
    h.image sy hz he (ho.mono fun _ hi => hi.right.1),ho,hh] with i hi hx hu hy hs
  obtain ⟨t,ht,het⟩ := hx
  obtain ⟨l,hl,hel⟩ := hu
  exact ⟨hi,⟨l,hl,t,ht,hel,het,(hi.anti.le_iff_ge ht hl).mp (by rw [het,hel];exact hy.1)⟩,hs.2.2.1⟩

lemma all_small {D : ι × ℝ → Prop} (hD : ∀ᶠ y in Peak.Inside F, D y) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ᶠ i in F, ∀ t ∈ Ioo 0 ε, D (i,t) := by
  obtain ⟨S,hS,V,hV,h⟩ := mem_prod_iff.mp hD
  obtain ⟨r,hr,hv⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hV
  filter_upwards [Ioo_mem_nhdsGT hr] with ε he
  filter_upwards [hS] with i hi t ht
  exact h (a := (i,t)) ⟨hi,hv ⟨ht.1,ht.2.trans he.2⟩⟩

end Pair
end CrossZero.UpperArc.Corner
