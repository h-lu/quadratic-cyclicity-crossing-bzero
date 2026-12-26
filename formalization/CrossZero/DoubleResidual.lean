module

public import CrossZero.DoubleRaw

@[expose] public section

/-! Hadamard division in the physical defects and in the drift.
The residual is evaluated at the admissible centre just constructed. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Double
open Horizontal Fiber Equator Pole
open Saddle hiding ref tip
variable {a c l u s t v β κ : ℝ} {p : Settings} {z : Plane} {x : Family}

variable {K : Set BasePoint} {b : Chart K (8+1)}
  {N : ℕ} {w : Weight b (N+1)} {U V m r e : ℝ} {g : Sector c κ} {d : g.Timing}
open Real
variable {f : Leg w c v 2}
open Center
namespace Patch
variable (h : Patch d b v e) (f) {y : Slice}
open Defect

lemma raw_axes {R : Data → ℝ} (hc : ContDiffAt ℝ 3 R (Center.seed 2 1 e)) :
    ContinuousAt (Pole.lin R) (Center.seed 2 1 e) ∧
    ContinuousAt (Pole.quad R) (Center.seed 2 1 e) ∧
    ContinuousAt (divide R) (Center.seed 2 1 e) := by
  have ht : ContDiffAt ℝ 3 (slice R) (Center.seed 2 1 e).1 :=
    hc.comp _ (f := fun x => (x,0)) (contDiffAt_id.prodMk contDiffAt_const)
  have hg : ContDiffAt ℝ 3 (Pole.axisSlice R) (Center.seed 2 1 e).1.1 :=
    hc.comp _ (f := fun x => ((x,0),0)) (by fun_prop)
  have hu := divide_smooth_zero (n := 1) (p := ((basePt 1 e,2),0)) ht
  have hv := divide_smooth_zero (n := 1) (p := (basePt 1 e,2)) hg
  exact ⟨hu.continuousAt.comp (x := Center.seed 2 1 e) (f := Prod.fst) continuousAt_fst,
    hv.continuousAt.comp (x := Center.seed 2 1 e) (f := fun x : Data => x.1.1) continuousAt_fst.fst,
    (divide_smooth_zero (n := 1) (p := (Center.seed 2 1 e).1) hc).continuousAt⟩

lemma composition {R : Family → ℝ} (hs : h.shared)
    (hc : ContDiffAt ℝ 3 R (first e))
    (hv : ∀ᶠ y in 𝓝 (centerPt e), h.live (Center.axis c y) → R (Center.axis c y) = 0) :
    ∃ U V W : Family → ℝ, ContinuousAt U (first e) ∧ ContinuousAt V (first e) ∧
      ContinuousAt W (first e) ∧ ∀ᶠ x in 𝓝 (first e), h.live x →
      R x = x.1.δ * W x + (Center.center c x).1.2*U x +
        x.1.a*(Center.center c x).1.1.2*V x := by
  let F := R ∘ chart c
  rw [← chart0 c] at hc
  obtain ⟨hl,hq,hd⟩ := raw_axes (R := F) (hc.comp _ (smooth_chart c e 3))
  have ht := encode_t c e
  have hu : ContinuousAt (Pole.lin F ∘ encode c) (first e) := by
    unfold ContinuousAt;rw [Function.comp_apply,encode0];exact hl.tendsto.comp ht
  have hh : ContinuousAt (Pole.quad F ∘ encode c) (first e) := by
    unfold ContinuousAt;rw [Function.comp_apply,encode0];exact hq.tendsto.comp ht
  have hw : ContinuousAt (divide F ∘ encode c) (first e) := by
    unfold ContinuousAt;rw [Function.comp_apply,encode0];exact hd.tendsto.comp ht
  refine ⟨_,fun x => (Pole.quad F ∘ encode c) x/x.1.a,_,hu,
    hh.div continuousAt_fst.fst.snd (show (2:ℝ) ≠ 0 from by norm_num),hw,?_⟩
  filter_upwards [h.project_live hs,(project_t c e).eventually hv,
    continuousAt_fst.eventually (regul c 2),continuousAt_fst.fst.snd.eventually
      (lt_mem_nhds (a := 0) zero_lt_two)] with x he hr hj ha hx
  have hz : Pole.rest F (encode c x) = 0 := hr (he hx)
  have ht' := Pole.split_axes F (encode c x)
  rw [hz,add_zero,show F (encode c x) = R x from congrArg R (chart_encode hj.1)] at ht'
  change 0 < x.1.a at ha
  rw [ht']
  change (Center.center c x).1.2 * _ + (Center.center c x).1.1.2 * _ + x.1.δ * _ = _
  simp only [Function.comp_apply]
  field_simp
  ring

end Patch
end CrossZero.UpperArc.Double
