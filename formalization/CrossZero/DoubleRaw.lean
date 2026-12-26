module

public import CrossZero.DoubleFrontAxis

@[expose] public section

/-! Centre projection before choosing a bounded or unbounded slow
scale. Physical drift is measured at the same normalized angle. -/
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

def scaled (c : ℝ) (x : Data) :=
  withAngle x (x.1.1.1.2 * Double.J c (Center.adjust c x).1)
def chart (c : ℝ) (x : Data) := Center.adjust c (scaled c x)
def encode (c : ℝ) (x : Family) := withAngle (Center.center c x) (x.1.a / Double.J c x.1)
def project (c : ℝ) (x : Family) : Slice :=
  (baseOf x, x.1.a / Double.J c x.1 * Double.J c (Center.axis c (baseOf x,x.1.a)).1)

lemma scaled0 (c e : ℝ) : scaled c (Center.seed 2 1 e) = Center.seed 2 1 e := by
  rw [scaled,adjust0,show Double.J c (atLimit 2 1) = 1 from J_ref c 2,mul_one];rfl

lemma chart0 (c e : ℝ) : chart c (Center.seed 2 1 e) = first e := by
  rw [chart,scaled0,adjust0];rfl
lemma encode0 (c e : ℝ) : encode c (first e) = Center.seed 2 1 e := by
  rw [encode,first,show ref 2 = atLimit 2 1 from rfl,center0]
  simp only [show Double.J c (atLimit 2 1) = 1 from J_ref c 2,div_one];rfl
lemma chart_encode (h : 0 < Double.J c x.1) : chart c (encode c x) = x := by
  have he : Double.J c (Center.adjust c (encode c x)).1 = Double.J c x.1 := by
    change Double.J c (Center.adjust c (Center.center c x)).1 = _
    rw [adjust_center]
  rw [chart,scaled,he,show (encode c x).1.1.1.2 = x.1.a/Double.J c x.1 from rfl,div_mul_cancel₀ _ h.ne']
  exact adjust_center c x

lemma smooth_chart (c e : ℝ) (n : ℕ) : ContDiffAt ℝ n (chart c) (Center.seed 2 1 e) := by
  have hi := adjust_c c 2 1 e n
  have hj : ContDiffAt ℝ n (Double.J c) (Center.adjust c (Center.seed 2 1 e)).1 := by rw [adjust0];exact J_c c 2 n
  have hu := hj.comp (Center.seed 2 1 e) (f := fun x => (Center.adjust c x).1) hi.fst
  have hh : ContDiffAt ℝ n (scaled c) (Center.seed 2 1 e) := by
    unfold scaled withAngle;fun_prop
  change ContDiffAt ℝ n (Center.adjust c ∘ scaled c) (Center.seed 2 1 e)
  apply ContDiffAt.comp _ _ hh
  rw [scaled0];exact hi

lemma encode_t (c e : ℝ) : Tendsto (encode c) (𝓝 (first e)) (𝓝 (Center.seed 2 1 e)) := by
  rw [← encode0 c e]
  have hi : ContinuousAt (Center.center c) (first e) := (center_c _ _ _ _ 1).continuousAt
  have hj := (J_c c 2 1).continuousAt.comp (x := first e) (f := @Prod.fst Settings ℝ)
    continuousAt_fst
  have hh : Double.J c (first e).1 ≠ 0 := by simp [first]
  apply ContinuousAt.tendsto
  unfold encode withAngle Settings.a
  fun_prop (disch := exact hh)

lemma project_t (c e : ℝ) : Tendsto (project c) (𝓝 (first e)) (𝓝 (centerPt e)) := by
  let Q (x : Family) : Slice := (baseOf x,x.1.a)
  have ht : Tendsto Q (𝓝 (first e)) (𝓝 (centerPt e)) :=
    (show ContinuousAt Q (first e) by unfold Q baseOf Settings.m Settings.a Settings.k;fun_prop)
  have hj := (J_c c 2 1).continuousAt.tendsto
  rw [J_ref] at hj
  have hh := (ht.snd_nhds.div (hj.comp continuousAt_fst.tendsto) one_ne_zero).mul
    (hj.comp ((axis_to c e).comp ht).fst_nhds)
  rw [div_one,mul_one] at hh
  exact ht.fst_nhds.prodMk_nhds hh

lemma project_same (c e : ℝ) : ∀ᶠ x in 𝓝 (first e),
    Same c x.1.flip (Center.axis c (project c x)).1.flip := by
  have ht := (axis_to c e).comp (project_t c e)
  filter_upwards [ht.fst_nhds.eventually (regul c 2)] with x he
  let q := (Center.axis c (project c x)).1
  have hq : 0 < Double.J c q := he.1
  refine ⟨rfl,?_⟩
  change -x.1.a/Double.J c x.1 = -(x.1.a/Double.J c x.1 * Double.J c q)/Double.J c q
  rw [neg_div,neg_div,mul_div_cancel_right₀ _ hq.ne']

lemma project_live (hs : h.shared) :
    ∀ᶠ x in 𝓝 (first e), h.live x → h.live (Center.axis c (project c x)) := by
  have ht := (swap_to e).comp ((axis_to c e).comp (project_t c e))
  filter_upwards [((swap_to e).prodMk_nhds ht.fst_nhds).eventually hs,project_same c e]
    with x hh he ha
  exact ⟨ha.1,hh he ha.2⟩

end Patch
end CrossZero.UpperArc.Double
