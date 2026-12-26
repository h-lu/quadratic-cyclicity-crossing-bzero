module

public import CrossZero.CornerCentral
public import CrossZero.PoleDivision

@[expose] public section

/-! Compare at fixed w times W(p,0). In that coordinate the
admissible side is exactly above max(0,-K), independent of the
defects, including at K=0. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Corner
open Horizontal Fiber Saddle
variable {c s t u v a w κ y : ℝ} {p : Settings} {x : Family} {z : Plane}

variable {K : Set BasePoint} {N : ℕ} {b : Chart K (8+1)}
  {W : Weight b (N+1)} {M : ℝ}
open Center
variable {l τ β : ℝ} {i : Triangle.Info} {s₀ : Slice}
open Defect

lemma raw_axes {R : Data → ℝ} (hc : ContDiffAt ℝ 3 R (Center.seed 1 0 0)) :
    ContinuousAt (Pole.lin R) (Center.seed 1 0 0) ∧
    ContinuousAt (Pole.quad R) (Center.seed 1 0 0) ∧
    ContinuousAt (divide R) (Center.seed 1 0 0) := by
  have ht : ContDiffAt ℝ 3 (slice R) (Center.seed 1 0 0).1 :=
    hc.comp _ (f := fun x => (x,0)) (contDiffAt_id.prodMk contDiffAt_const)
  have hg : ContDiffAt ℝ 3 (Pole.axisSlice R) (Center.seed 1 0 0).1.1 :=
    hc.comp _ (f := fun x => ((x,0),0)) (by fun_prop)
  have hu := divide_smooth_zero (n := 1) (p := ((basePt 0 0,1),0)) ht
  have hv := divide_smooth_zero (n := 1) (p := (basePt 0 0,1)) hg
  exact ⟨hu.continuousAt.comp (x := Center.seed 1 0 0) (f := Prod.fst) continuousAt_fst,
    hv.continuousAt.comp (x := Center.seed 1 0 0) (f := fun x : Data => x.1.1) continuousAt_fst.fst,
    (divide_smooth_zero (n := 1) (p := (Center.seed 1 0 0).1) hc).continuousAt⟩


namespace End
variable (e : End c)

def mapped (y : Data) := e.back (adjust c y)
def encode (x : Family) := center c (e.direct x)
def sliceOf (x : Family) : Slice := (baseOf (e.direct x),x.1.a)
def project (x : Family) : Slice :=
  (((x.1.m,x.1.k),(e.back (axis c (e.sliceOf x))).2),x.1.a)

@[simp] lemma mapped0 : e.mapped (seed 1 0 0) = tip := by
  rw [mapped,adjust0];exact e.back0
@[simp] lemma encode0 : e.encode tip = seed 1 0 0 := by
  rw [encode,e.direct0];exact center0 ..
lemma mapped_c : ContDiffAt ℝ 3 e.mapped (seed 1 0 0) := by
  have hh := e.back_c.of_le (show 3 ≤ (19:ℕ∞ω) by norm_num)
  rw [show tip = adjust c (seed 1 0 0) from (adjust0 ..).symm] at hh
  exact hh.comp _ (adjust_c c 1 0 0 3)
lemma encode_t : Tendsto e.encode (𝓝 tip) (𝓝 (seed 1 0 0)) := by
  rw [← e.encode0]
  have hh : ContinuousAt (center c) (e.direct tip) := by
    rw [e.direct0];exact (center_c c 1 0 0 1).continuousAt
  exact hh.comp (f := e.direct) e.direct_c.continuousAt

lemma slice_t : Tendsto e.sliceOf (𝓝 tip) (𝓝 mid) :=
  e.encode_t.fst_nhds.fst_nhds.fst_nhds
lemma project_t : Tendsto e.project (𝓝 tip) (𝓝 mid) := by
  have ht := e.back_c.continuousAt.tendsto.comp ((to_axis c).comp e.slice_t)
  rw [e.back0] at ht
  exact (e.slice_t.fst_nhds.fst_nhds.prodMk_nhds ht.snd_nhds).prodMk_nhds e.slice_t.snd_nhds

end End
namespace Pair
variable (h : Pair W c v)

lemma project_live : ∀ᶠ x in 𝓝 tip, h.live x →
    h.live (axis c (h.e.project x)) ∧ h.e.mapped (h.e.encode x) = x := by
  filter_upwards [((to_axis c).comp h.e.slice_t).eventually h.e.physical,h.e.access]
    with x hh he hx
  refine ⟨⟨hx.1,hh (he hx.2).1⟩,?_⟩
  rw [End.mapped,End.encode,adjust_center,(he hx.2).2]

lemma composition {R : Family → ℝ}
    (hc : ContDiffAt ℝ 3 R tip)
    (hv : ∀ᶠ y in 𝓝 mid, h.live (axis c y) → R (axis c y) = 0) :
    ∃ U V D : Family → ℝ, ContinuousAt U tip ∧ ContinuousAt V tip ∧
      ContinuousAt D tip ∧ ∀ᶠ x in 𝓝 tip, h.live x →
      R x = x.1.δ * D x + (center c x).1.2*U x +
        x.1.a*(center c x).1.1.2*V x := by
  let F := R ∘ h.e.mapped
  rw [← h.e.mapped0] at hc
  obtain ⟨hl,hq,hd⟩ := raw_axes (R := F) (hc.comp _ h.e.mapped_c)
  have ht := h.e.encode_t
  have hu : ContinuousAt (Pole.lin F ∘ h.e.encode) tip := by
    unfold ContinuousAt;rw [Function.comp_apply,h.e.encode0];exact hl.tendsto.comp ht
  have hh : ContinuousAt (Pole.quad F ∘ h.e.encode) tip := by
    unfold ContinuousAt;rw [Function.comp_apply,h.e.encode0];exact hq.tendsto.comp ht
  have hw : ContinuousAt (divide F ∘ h.e.encode) tip := by
    unfold ContinuousAt;rw [Function.comp_apply,h.e.encode0];exact hd.tendsto.comp ht
  refine ⟨_,fun x => (Pole.quad F ∘ h.e.encode) x/x.1.a,_,hu,
    hh.div continuousAt_fst.fst.snd one_ne_zero,hw,?_⟩
  filter_upwards [h.project_live,h.e.project_t.eventually hv,
    continuousAt_fst.fst.snd.eventually (lt_mem_nhds zero_lt_one)] with x he hr ha hx
  have hz : Pole.rest F (h.e.encode x) = 0 := hr (he hx).1
  have ht' := Pole.split_axes F (h.e.encode x)
  rw [hz,add_zero,show F (h.e.encode x) = R x from congrArg R (he hx).2] at ht'
  change 0 < x.1.a at ha
  rw [ht']
  change (center c x).1.2 * _ + (center c x).1.1.2 * _ + x.1.δ * _ = _
  simp only [Function.comp_apply]
  field_simp
  ring

end Pair
end CrossZero.UpperArc.Corner
