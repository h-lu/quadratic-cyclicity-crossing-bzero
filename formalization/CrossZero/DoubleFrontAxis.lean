module

public import CrossZero.DoubleContinuation

@[expose] public section

/-! Passage at the centre for the front patch. At fixed normalized
angle parameter every defect variation keeps the same angular domain. -/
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

def Same (c : ℝ) (p q : Settings) := p.k = q.k ∧ tilt c p = tilt c q

lemma Allowed.shift {q : Settings} (hp : Allowed c κ p t) (he : Same c p q)
    (hq : 0 < J c q) : Allowed c κ q t := by
  intro u hu
  have hv := hp _ hu
  rw [D,he.1,he.2] at hv
  exact mul_pos (pow_pos hq 2) (pos_of_mul_pos_right hv (sq_nonneg _))

def Patch.shared (h : Patch d b v e) :=
  ∀ᶠ x in 𝓝 (hub e,baseP), Same c x.1.1 x.2 → 0 < h.tag x.1 → 0 < h.tag (x.2,x.1.2)

namespace Sector.Landing
variable (h : g.Landing b U v) (d) (f) (hc : 0 < c) (hU : g.Extent U)

lemma box (g : Sector c κ) : ∀ᶠ t in 𝓝 (0:ℝ), 1-t ∈ Icc (start κ) (high κ) :=
  (show ContinuousAt (fun t : ℝ => 1-t) 0 by fun_prop).eventually
    (by simp only [_root_.sub_zero];exact Icc_mem_nhds g.toFactor.start_lt g.toFactor.high_gt)

lemma shared : (h.patch d hc hU).shared := by
  unfold Patch.shared
  filter_upwards [continuousAt_fst.fst.eventually g.good,continuousAt_snd.eventually g.good,
    continuousAt_fst.snd.eventually (box g),continuousAt_snd.eventually (regul c (-2))]
    with x hp hq ht hu he hv
  exact mul_pos hU.pos (hq.positive _ ht
    (((hp.iff_pos ht).mp (pos_of_mul_pos_right hv hU.pos.le)).shift he hu.1))

lemma rise : ∀ᶠ r in 𝓝[>] (0:ℝ), 1 < h.R (hub r) ∧ ContinuousAt h.R (hub r) := by
  have ht : Tendsto hub (𝓝[>] 0) (𝓝 mark) :=
    tendsto_const_nhds.prodMk_nhds nhdsWithin_le_nhds
  have hh : HasDerivAt (fun r => h.R (hub r)) (lastD h.R mark) 0 :=
    lastD_eq (n := 9) h.smooth
  filter_upwards [(Chords.signs_of_deriv_pos hh h.positive).2,
    ht.eventually (h.smooth.eventually (by simp))] with r hr he
  exact ⟨h.value.symm.trans_lt hr,he.continuousAt⟩

include f in
theorem admission (hr : Station w c v (-2) 1) : (h.patch d hc hU).admission := by
  refine Patch.in_from (h := h.patch d hc hU) f hr h.rise ?_
  filter_upwards [Patch.vary_box (P := fun y => 1-y.1.2 ∈ Icc (start κ) (high κ))
    ((show Tendsto (fun y : Slice => y.1.2) (𝓝 (Patch.centerPt 0)) (𝓝 0) from
      continuousAt_fst.snd).eventually (box g))] with r hi
  have ht := ((Patch.swap_to 0).comp (Patch.axis_to c 0)).fst_nhds
  filter_upwards [ht.eventually g.good,hi] with y hy he hp t ht
  have hl : 0 < U*g.B ((Center.axis c y).1.flip,1-y.1.2) := hp.2
  have hh := he.2 t ht
  have hi := he.2 y.1.2 (left_mem_Icc.mpr he.1)
  have hd := (hy.iff_pos hi).mp (pos_of_mul_pos_right hl hU.pos.le)
  exact ⟨hp.1,mul_pos hU.pos (hy.positive _ hh (hd.mono (sub_le_sub_left ht.1 1)))⟩

end Sector.Landing
end CrossZero.UpperArc.Double
