module

public import CrossZero.UpperSection

@[expose] public section

/-! At zero scale the horizontal vector field follows the very
same limiting linear trajectories. The scale relation is checked
before projecting, including the extra χ component. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc
open Horizontal Fiber
variable {n : ℕ} {K : Set BasePoint} {z : Plane} {c a k : ℝ}

def fastClock (z : Plane) := ratio z*z.2

lemma ratio_mul (hz : z.1 < 0) : ratio z*z.1 = -1 := div_mul_cancel₀ _ hz.ne

lemma horizontal_W (a k c : ℝ) (hz : z.1 < 0) :
    W c (atFoot (atLimit a k,ratio z)) (verticalScale z) =
      z.2*(ratio z)^2*(linear a k z).1 := by
  have hh : 0 < 1+ratio z := add_pos zero_lt_one (ratio_pos hz)
  have hi := ratio_mul hz
  simp only [W,polynomial,tilt,verticalScale,linear,atFoot,BasePoint.u,BasePoint.χ,atLimit,
    Settings.m,Settings.a,Settings.k,Settings.g,Settings.b,zero_mul,_root_.sub_zero,add_zero]
  field_simp
  linear_combination -a*z.2*ratio z*hi

lemma ratio_jet (a k c : ℝ) (hz : z.1 < 0) :
    Jet ratio z (fastClock z • linear a k z)
      (ratio z * W c (atFoot (atLimit a k,ratio z)) (verticalScale z)) := by
  have hi := Jet.identity z (fastClock z • linear a k z)
  refine ((Jet.const _ _ (-1:ℝ)).div hi.fst hz.ne).change ?_
  rw [horizontal_W _ _ _ hz]
  simp only [Prod.smul_fst,smul_eq_mul,fastClock,ratio]
  have hn := hz.ne
  field_simp
  ring

lemma vertical_jet (a k c : ℝ) (hz : z.1 < 0) :
    Jet verticalScale z (fastClock z • linear a k z)
      (Horizontal.vertical c (atFoot (atLimit a k,ratio z)) (verticalScale z)) := by
  have hr := ratio_jet a k c hz
  have hi := (Jet.identity z (fastClock z • linear a k z)).snd
  have hy : Jet (fun z : Plane => z.2) z (fastClock z • linear a k z) (-z.2) := by
    refine hi.change ?_
    change ratio z*z.2*z.1 = _
    linear_combination z.2*ratio_mul hz
  refine ((hy.mul hr).mul ((Jet.const _ _ (1:ℝ)).add hr)).change ?_
  have hh : 0 < 1+ratio z := add_pos zero_lt_one (ratio_pos hz)
  let w := W c (atFoot (atLimit a k,ratio z)) (verticalScale z)
  have hf : Horizontal.force c (atFoot (atLimit a k,ratio z)) = 0 := by
    simp [Horizontal.force,atFoot,atLimit,Settings.δ]
  rw [Horizontal.vertical,hf,add_zero]
  change z.2*ratio z*(0+ratio z*w)+(z.2*(ratio z*w)+ -z.2*ratio z)*(1+ratio z) =
    z.2*ratio z*(1+ratio z)*(-1+(2-1/(1+ratio z))*w)
  field_simp
  ring

lemma encode_jet (a k c : ℝ) (hz : z.1 < 0) :
    Jet (encode c (atLimit a k)) z (fastClock z • linear a k z)
      (Horizontal.field (encode c (atLimit a k) z)) := by
  let p := atLimit a k
  let v := fastClock z • linear a k z
  let w := W c (atFoot (p,ratio z)) (verticalScale z)
  have hr := ratio_jet a k c hz
  have hh : 0 < 1+ratio z := add_pos zero_lt_one (ratio_pos hz)
  have hu : Jet (fun s => p.m*ratio s) z v (w*(p.m*ratio z)) := by
    refine (hr.scalar p.m).change ?_
    simp [p]
  have hx : Jet (fun s => 1/(1+ratio s)) z v
      (w*(-(1/(1+ratio z))*(1-1/(1+ratio z)))) := by
    refine ((Jet.const _ _ (1:ℝ)).div ((Jet.const _ _ (1:ℝ)).add hr) hh.ne').change ?_
    change (0*(1+ratio z)-1*(0+ratio z*w))/(1+ratio z)^2 = _
    field_simp
    ring
  have hp : Jet (fun _ => p) z v (w • (0:Settings)) := by
    rw [smul_zero];exact Jet.const _ _ _
  exact (Jet.const _ _ c).prod ((hp.prod (hu.prod hx)).prod (vertical_jet a k c hz))

end CrossZero.UpperArc
