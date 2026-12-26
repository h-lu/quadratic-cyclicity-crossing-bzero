module

public import CrossZero.CornerGraphLaw
public import CrossZero.PeakJets

@[expose] public section

/-! Strong projection in the multiplicative horizontal action.
Both t=0 and the sign of the deviation are thereby preserved. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Corner
open Horizontal Fiber Saddle
variable {c s t u v a w κ y : ℝ} {p : Settings} {x : Family} {z : Plane}

namespace Graph
variable (g : Graph c)

def move (z : Plane) := z.1*Real.exp z.2
def rates (x : Lift) : Plane :=
  let r := arg x.1 x.2.1
  (g.curve r+x.2.2,g.decay r-C c r.1*x.2.2)
def model (x : Bundle) : Bundle :=
  (0,x.2.1*g.curve (x.1,x.2.1),-g.decay (x.1,x.2.1)*x.2.2)
def position (x : Bundle) : Family := (x.1,x.2.1)
def delta (x : Bundle) := x.2.2-g.curve (position x)
def scaledX (κ : ℝ) (x : Bundle) : Lift :=
  (par κ x.1,x.2.1/κ,g.delta x)
def flatten (b : Bundle → Plane) (x : Bundle) : Bundle :=
  (x.1,x.2.1*Real.exp (b x).1,g.delta x*Real.exp (b x).2)

lemma delta_c : ContDiff ℝ 19 g.delta :=
  contDiff_snd.snd.sub (g.curve_c.comp (f := position) (contDiff_fst.prodMk contDiff_snd.fst))
@[simp] lemma delta0 : g.delta zeroX = 0 := by
  change (0:ℝ)-g.curve tip = 0
  rw [g.curve_tip,_root_.sub_zero]

lemma scaled_c (κ : ℝ) : ContDiff ℝ 19 (g.scaledX κ) :=
  (show ContDiff ℝ 19 (fun x : Bundle => par κ x.1) by unfold par;fun_prop).prodMk
    ((contDiff_snd.fst.div_const κ).prodMk g.delta_c)
lemma compact_rates : Rates g.rates id move box (16+2) := by
  let r (x : Lift) := arg x.1 x.2.1
  have hr : ContDiff ℝ 18 r := by unfold r arg;fun_prop
  have hh := (g.curve_c.of_le (show 18 ≤ (19:ℕ∞ω) by norm_num)).comp hr
  have hc : ContDiff ℝ 18 g.rates := (hh.add contDiff_snd.snd).prodMk
    ((g.decay_c.comp hr).sub (((C_c c).comp hr.fst).mul contDiff_snd.snd))
  refine ⟨fun _ _ => hc.contDiffAt,fun _ _ => contDiffAt_id,
    fun _ _ => contDiffAt_fst.mul contDiffAt_snd.exp,fun _ _ => by simp [move],?_⟩
  intro y _
  filter_upwards with x
  simp [rates,show arg 0 x = tip by simp [arg,tip]]

lemma action : Action id move box := by
  intro y _
  filter_upwards with q
  refine ⟨by simp [move],fun a b => ?_⟩
  have hi := Jet.identity q (a • id q.1,b)
  exact (hi.fst.mul hi.snd.exp).change (by simp [move];ring)

lemma delta_eq {x : Bundle}
    (he : x.2.1*g.curve (position x)*lastD g.curve (position x) =
      G c (position x) (g.curve (position x))) :
    G c (position x) x.2.2 - lastD g.curve (position x)*(x.2.1*x.2.2) =
      -(g.decay (position x)-C c x.1*g.delta x)*g.delta x := by
  unfold G at he ⊢
  simp only [decay,delta,position] at *
  linear_combination -he

lemma scaled_jet (hκ : 0 < κ) :
    ∀ᶠ x in 𝓝 zeroX, Jet (g.scaledX κ) x (field c x)
      (velocity g.rates id (g.scaledX κ x)) := by
  have ht : Tendsto position (𝓝 zeroX) (𝓝 tip) :=
    (show ContinuousAt position zeroX by unfold position;fun_prop)
  filter_upwards [ht.eventually g.tangent] with x hx
  have hi := Jet.identity x (field c x)
  have hj := (Jet.const x (field c x) κ).prod (hi.fst.sub (Jet.const x (field c x) origin))
  have hd := hi.snd.fst.div (Jet.const _ _ κ) hκ.ne'
  have hh := (Jet.last (p := x.1) (x := x.2.1)
    (g.curve_c.differentiable (by norm_num) _)).comp (f := position) (x := x) (hi.fst.prod hi.snd.fst)
  refine (hj.prod (hd.prod (hi.snd.snd.sub hh))).change ?_
  have he := arg_local hκ (position x)
  change arg (par κ x.1) (x.2.1/κ) = _ at he
  simp only [velocity,scaledX,rates,he,id_eq,smul_eq_mul,field,Prod.mk.injEq,
    _root_.sub_zero]
  refine ⟨rfl,?_,g.delta_eq hx⟩
  simp only [delta]
  field_simp
  ring

end Graph
end CrossZero.UpperArc.Corner
