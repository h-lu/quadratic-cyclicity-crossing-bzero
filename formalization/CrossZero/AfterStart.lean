module

public import CrossZero.AfterPath

@[expose] public section

/-! Restore the true field for a variable starting point. The
initial chart is normalized with s=T(a,e) throughout the path. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Equator
open Horizontal Fiber
variable {p : Settings} {c s a u T : ℝ} {z : Plane} {x : Family}

lemma general_arc (hc : 0 < c) (hm : 0 < x.1.m) (hs : 0 < x.2) (hu : 0 < u)
    {w : ℝ → Plane} (ha : Arc (flow c) (domain c) (x,u) z w) :
    Above (x.1.actual c).field (read c x z) (read c x (w 1)) := by
  let a (t : ℝ) := u*x.2*(c*x.1.m)/speed c x (w t)
  have hp (t) (ht : t ∈ Icc (0:ℝ) 1) : 0 < a t :=
    div_pos (mul_pos (mul_pos hu hs) (mul_pos hc hm)) (ha.mem _ ht).2.1
  have hca : ContinuousOn a (Icc 0 1) := by
    intro t ht
    have hf := (speed_c (r := 1) c ((x,u),w t) (ha.mem _ ht).1).continuousAt.comp
      (f := fun r => ((x,u),w r)) (continuousAt_const.prodMk (ha.ode _ ht).continuousAt)
    exact (continuousAt_const.div hf (ha.mem _ ht).2.1.ne').continuousWithinAt
  let γ (t : ℝ) := read c x (w t)
  have hd (t) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt γ (a t • (x.1.actual c).field.eval (γ t)) t :=
    (read_jet hc hm hs (ha.mem _ ht).1 (ha.mem _ ht).2.1 u).along (ha.ode _ ht)
  obtain ⟨R,hR,η,he,h0,h1,hη⟩ := Saddle.reclock hp hca hd
  refine ⟨R,hR,η,he,?_,h1,fun t ht => ?_⟩
  · rw [h0];unfold γ;rw [ha.start]
  · obtain ⟨u,hu,hu'⟩ := hη t ht
    rw [hu'];unfold γ;rw [read,original_q]
    exact (one_lt_div (by positivity : 0 < (c*x.1.m)^2)).mpr ((lt_div_iff₀ hs).mpr (ha.mem _ hu).2.2)


end CrossZero.UpperArc.Equator

namespace CrossZero.UpperArc.Double.After
open Horizontal Fiber Equator Pole
open Saddle hiding ref tip
variable {a c l t s u v r e U V κ : ℝ} {p : Settings} {x : Family} {z : Plane}
  {K : Set BasePoint} {n : ℕ} {b : Chart K n} {g : Sector c κ}

structure Box (g : Sector c κ) (a e : ℝ) : Prop where
  pos : 0 < a
  lo : 0 ≤ e
  hi : e < endR a
  extent : ∃ U, g.Extent U ∧ a ≤ U ∧ T a e < U

namespace Box
variable (h : Box g a e)
include h
lemma below : e < 1 := h.hi.trans (end_lt h.pos)
lemma nonneg : 0 ≤ T a e := mul_nonneg h.lo (A_pos h.pos h.below).le
lemma near : ∀ᶠ t in 𝓝 e, 0 ≤ t → Box g a t := by
  obtain ⟨U,hU,ha,hv⟩ := h.extent
  filter_upwards [gt_mem_nhds h.hi,(T_d a h.below).continuousAt.eventually (gt_mem_nhds hv)]
    with t ht hv' ht'
  exact ⟨h.pos,ht',ht,U,hU,ha,hv'⟩
lemma angle :
    ContDiffAt ℝ 16 g.U (baseP,T a e,1+a) ∧ g.U (baseP,T a e,1+a) = 1+a := by
  obtain ⟨U,hU,ha,hv⟩ := h.extent
  have hl := h.pos
  have ht : T a e ∈ Icc 0 U := ⟨h.nonneg,hv.le⟩
  have hw : 1+a ∈ Icc 1 (1+U) := ⟨by linarith,by linarith⟩
  exact ⟨hU.smooth _ ht _ hw,hU.equal _ ht _ hw⟩

end Box

def mass (c a : ℝ) (x : Family) := (1-T a x.2)/slope c x.1
def data (a : ℝ) (x : Family) : Family := (x.1,T a x.2)
def initial (g : Sector c κ) (a : ℝ) (x : Family) : Plane :=
  (g.U (x.1,T a x.2,1+a)/(T a x.2+mass c a x),mass c a x)
def launch (g : Sector c κ) (a : ℝ) (y : Trial) : Equator.Local :=
  ((data a y.1,run a y.2),initial g a y.1)
def finish (g : Sector c κ) (a : ℝ) (y : Trial) :=
  endMap (Equator.flow c) (domain c) (launch g a y)

lemma mass_ref (c a e : ℝ) : mass c a (baseP,e) = 1-T a e := by simp [mass,baseP]

lemma initial_ref (h : Box g a e) :
    initial g a (baseP,e) = (1+a,1-T a e) := by
  simp only [initial,h.angle.2,mass_ref,add_sub_cancel,div_one]

lemma read_initial (g : Sector c κ) (a : ℝ) (ht : 0 < T a x.2)
    (hs : 0 < slope c x.1) (hm : 0 < T a x.2+mass c a x) :
    Equator.read c (data a x) (initial g a x) = g.read x.1 (T a x.2) (1+a) := by
  apply congrArg (original (c*x.1.m))
  have hv : 0 < T a x.2+(1-T a x.2)/slope c x.1 := hm
  simp only [data,xy,cart,base,initial,Sector.out,loc,mass,Prod.ext_iff]
  have hz := mul_pos hv hs
  rw [add_mul,div_mul_cancel₀ _ hs.ne'] at hz
  constructor <;> field_simp

lemma initial_c (h : Box g a e) : ContDiffAt ℝ 16 (initial g a) (baseP,e) := by
  have ht := (T_c a h.below 16).comp (baseP,e) (f := Prod.snd) contDiffAt_snd
  have hs := (slope_c c (-2) 16).comp (baseP,e) (f := Prod.fst) contDiffAt_fst
  have hm : ContDiffAt ℝ 16 (mass c a) (baseP,e) :=
    (contDiffAt_const.sub ht).div hs (by simp [baseP])
  have hu := h.angle.1.comp (baseP,e) (f := fun x : Family => (x.1,T a x.2,1+a))
    (contDiffAt_fst.prodMk (ht.prodMk contDiffAt_const))
  exact (hu.div (ht.add hm) (by simp [mass_ref])).prodMk hm

lemma launch_c (h : Box g a e) (hr : 0 < r) :
    ContDiffAt ℝ 16 (launch g a) ((baseP,e),r) := by
  have ht : ContDiffAt ℝ 16 (data a) (baseP,e) :=
    contDiffAt_fst.prodMk ((T_c a h.below 16).comp (baseP,e) (f := Prod.snd) contDiffAt_snd)
  refine ((ht.comp ((baseP,e),r) (f := Prod.fst) contDiffAt_fst).prodMk
    (g := fun y : Trial => run a y.2) ?_).prodMk
    ((initial_c h).comp ((baseP,e),r) (f := Prod.fst) contDiffAt_fst)
  unfold run
  fun_prop (disch := exact hr.ne')

end CrossZero.UpperArc.Double.After
