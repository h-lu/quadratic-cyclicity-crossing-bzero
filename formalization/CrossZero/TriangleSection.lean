module

public import CrossZero.TriangleLine

@[expose] public section

/-! In zero drift the scaled field pushes exactly through the
horizontal entrance chart, also at positive scale. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc
open Horizontal Fiber
variable {p : Settings} {c k l y τ β a : ℝ} {z : Plane} {K : Set BasePoint} {n : ℕ}
namespace Triangle

lemma horizontal_W (hz : z.1 < 0) :
    W c (atFoot (p,ratio z)) (verticalScale z) =
      (ratio z)^2*(scaled c p z).1 := by
  have hh : 0 < 1+ratio z := add_pos zero_lt_one (ratio_pos hz)
  have hi := ratio_mul hz
  simp only [W,polynomial,tilt,verticalScale,scaled,atFoot,BasePoint.u,BasePoint.χ]
  have hn := hz.ne
  unfold ratio at *
  field_simp [show z.1 + -1 ≠ 0 by linarith,show -1+z.1 ≠ 0 by linarith,show z.1-1 ≠ 0 by linarith]
  ring

lemma ratio_jet (hz : z.1 < 0) :
    Jet ratio z (ratio z • scaled c p z)
      (ratio z * W c (atFoot (p,ratio z)) (verticalScale z)) := by
  have hi := Jet.identity z (ratio z • scaled c p z)
  refine ((Jet.const _ _ (-1:ℝ)).div hi.fst hz.ne).change ?_
  rw [horizontal_W hz]
  simp only [Prod.smul_fst,smul_eq_mul,ratio]
  have hn := hz.ne
  field_simp
  ring

lemma vertical_jet (hδ : p.δ = 0) (hz : z.1 < 0) :
    Jet verticalScale z (ratio z • scaled c p z)
      (Horizontal.vertical c (atFoot (p,ratio z)) (verticalScale z)) := by
  have hr := ratio_jet (p := p) (c := c) hz
  have hi := (Jet.identity z (ratio z • scaled c p z)).snd
  have hy : Jet (fun z : Plane => z.2) z (ratio z • scaled c p z) (-z.2) := by
    refine hi.change ?_
    change ratio z*(scaled c p z).2 = _
    rw [scaled,hδ];simp only [mul_zero,add_zero,← mul_assoc,ratio_mul hz,neg_one_mul]
  refine ((hy.mul hr).mul ((Jet.const _ _ (1:ℝ)).add hr)).change ?_
  have hh : 0 < 1+ratio z := add_pos zero_lt_one (ratio_pos hz)
  let w := W c (atFoot (p,ratio z)) (verticalScale z)
  have hf : Horizontal.force c (atFoot (p,ratio z)) = 0 := by
    simp [Horizontal.force,atFoot,hδ]
  rw [Horizontal.vertical,hf,add_zero]
  change z.2*ratio z*(0+ratio z*w)+(z.2*(ratio z*w)+ -z.2*ratio z)*(1+ratio z) =
    z.2*ratio z*(1+ratio z)*(-1+(2-1/(1+ratio z))*w)
  field_simp
  ring

lemma encode_jet (hδ : p.δ = 0) (hz : z.1 < 0) :
    Jet (encode c p) z (ratio z • scaled c p z)
      (Horizontal.field (encode c p z)) := by
  let v := ratio z • scaled c p z
  let w := W c (atFoot (p,ratio z)) (verticalScale z)
  have hr := ratio_jet (p := p) (c := c) hz
  have hh : 0 < 1+ratio z := add_pos zero_lt_one (ratio_pos hz)
  have hu : Jet (fun s => p.m*ratio s) z v (w*(p.m*ratio z)) := by
    refine (hr.scalar p.m).change ?_
    change p.m*(ratio z*w) = _
    ring
  have hx : Jet (fun s => 1/(1+ratio s)) z v
      (w*(-(1/(1+ratio z))*(1-1/(1+ratio z)))) := by
    refine ((Jet.const _ _ (1:ℝ)).div ((Jet.const _ _ (1:ℝ)).add hr) hh.ne').change ?_
    change (0*(1+ratio z)-1*(0+ratio z*w))/(1+ratio z)^2 = _
    field_simp
    ring
  have hp : Jet (fun _ => p) z v (w • (0:Settings)) := by
    rw [smul_zero];exact Jet.const _ _ _
  exact (Jet.const _ _ c).prod ((hp.prod (hu.prod hx)).prod (vertical_jet (c := c) hδ hz))

end CrossZero.UpperArc.Triangle
