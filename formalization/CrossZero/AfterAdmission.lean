module

public import CrossZero.AfterGap

@[expose] public section

/-! The centre comparison uses admissible passages of both sides
of the same original field. The common angular condition survives
variation of the two centre defects. -/
noncomputable section
open Set Filter Topology Real
open scoped ContDiff
namespace CrossZero.UpperArc.Double.After
open Horizontal Fiber Equator Pole
open Saddle hiding ref tip
variable {a c l t s u v r e U V κ : ℝ} {p : Settings} {x : Family} {z : Plane}
  {K : Set BasePoint} {b : Chart K (8+1)} {g : Sector c κ}
variable {d : g.Timing} {N : ℕ} {w : Weight b (N+1)} {f : Leg w c v 2}
open Center
namespace Profile
variable (h : Profile g b a e v) (d) (hc : 0 < c) (f)

lemma shared : (h.patch d hc).shared := by
  unfold Patch.shared
  filter_upwards [continuousAt_fst.fst.eventually g.good,continuousAt_snd.eventually g.good,
    continuousAt_fst.eventually (tag_live h.box),continuousAt_snd.eventually (regul c (-2))]
    with x hp hq ht hu he hv
  obtain ⟨_,hy,hb⟩ := ht hv
  have hw := (valid h.box).2
  exact mul_pos hy.1 (hq.positive _ hw (((hp.iff_pos hw).mp hb).shift he hu.1))

include f in
lemma admission (hr : Station w c v (-2) 1) : (h.patch d hc).admission := by
  have ht := Patch.axis_to c e
  have hu := (Patch.swap_to e).comp ht
  unfold Patch.admission
  filter_upwards [ht.eventually ((h.patch d hc).gates f hr),
    hu.fst_nhds.eventually (discriminant h.box.pos g.toFactor.pos),
    hu.fst_nhds.eventually g.good,hu.eventually (tag_live h.box),
    hu.fst_nhds.eventually (regul c (-2)),continuousAt_fst.eventually (ok c 1 e)]
    with y hg hd hh hv hj hy hp
  have hb := ((hh.iff_pos (valid h.box).2).mp (hv hp.2).2.2)
  have he := After.axis_gap (y := y) hy hp.1 hj.2.1 (hd hb)
  have hq := (hg hp).1
  apply hq.domain.mpr
  exact ⟨permitted b hq.left.scale hq.left.ratio hq.left.sign rfl he,
    permitted b hq.right.scale hq.right.ratio hq.right.sign
      (by simp [Center.axis,Center.raw,Settings.δ])
      (by simpa only [Settings.flip_b,Settings.flip_g,neg_sq] using he)⟩

end Profile
end CrossZero.UpperArc.Double.After
