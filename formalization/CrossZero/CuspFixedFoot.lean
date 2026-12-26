module

public import CrossZero.CuspInlet

@[expose] public section

/-! Fixed-foot derivative of the logarithmic action. Its small
denominator is cancelled by the very speed that weights the estimate. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Cusp
open Horizontal
variable {K : Set BasePoint} {n N : ℕ} {b : Chart K (n+1)} {W : Weight b (N+1)}
  {p : Settings} {x : BasePoint} {c a k θ l r u v y : ℝ}
open UpperArc
variable {z : Zoom}

def paramD (F : Foot → ℝ) (θ : ℝ) (x : Foot) :=
  fderiv ℝ F x (direction θ,0)

lemma partial_c {F : Foot → ℝ} {x : Foot} (h : ContDiffAt ℝ 1 F x) :
    ContinuousAt (fun u : ℝ × Foot => paramD F u.1 u.2) (0,x) :=
  ((h.continuousAt_fderiv (by simp)).comp continuousAt_snd).clm_apply
    ((direction_cont.continuousAt.comp continuousAt_fst).prodMk continuousAt_const)

def slide (x : Foot) (θ t : ℝ) : Foot := (shift x.1 θ t,x.2)

@[simp] lemma slide_zero (x : Foot) (θ : ℝ) : slide x θ 0 = x := by simp [slide]

lemma slide_d (x : Foot) (θ : ℝ) : HasDerivAt (slide x θ) (direction θ,0) 0 :=
  (shift_deriv x.1 θ 0).prodMk (hasDerivAt_const _ x.2)

lemma partial_law {F : Foot → ℝ} {x : Foot} (h : DifferentiableAt ℝ F x) (θ : ℝ) :
    HasDerivAt (F ∘ slide x θ) (paramD F θ x) 0 :=
  h.hasFDerivAt.comp_hasDerivAt_of_eq _ (slide_d x θ) (slide_zero x θ).symm

structure ClearInlet (W : Weight b (N+1)) (c v : ℝ) (x : Foot) : Prop where
  inlet : ∀ᶠ z in 𝓝 x, Inlet W c v z
  path : ClearPath b c x
  unit : ContDiffAt ℝ 1 (logUnit W c v) x

lemma station_open (h : Station W c v p.a p.k) (hd : p.δ = 0) (hy : 0 ≤ y) :
    ∀ᶠ z in 𝓝 ((0:ℝ),p,y), b.OpenPath c z → ClearInlet W c v (zoom z) := by
  have ht : Tendsto zoom (𝓝 (0,p,y)) (𝓝 (atLimit p.a p.k,y)) := by
    rw [← zoom_zero hd]
    exact (zoom_c (s := 1)).continuous.tendsto _
  filter_upwards [ht.eventually (eventually_eventually_nhds.mpr (inlet_near h hy)),
    ht.eventually ((logUnit_c h hy).eventually (by simp))] with z hi hc ho
  refine ⟨?_,by rw [ClearPath,← show largeEntry z = (zoom z).1.m*(zoom z).2 from
    largeEntry_eq z]; exact ho.2.2.2,hc⟩
  have h₀ : 0 < (zoom z).2 := ho.2.2.1
  filter_upwards [hi,(continuous_fst.fst.fst.tendsto (zoom z)).eventually
    (lt_mem_nhds (entry_pos ho).1),(continuous_snd.tendsto _).eventually
      (lt_mem_nhds h₀)] with x hx hm hx'
  exact hx hm hx'

namespace ClearInlet
variable {x : Foot} (h : ClearInlet W c v x)
include h

lemma near : ∀ᶠ z in 𝓝 x, ClearInlet W c v z := by
  have hi := h.inlet.self_of_nhds
  have hc := (dot_c (n := n+1) hi.smooth).continuousAt
  filter_upwards [eventually_eventually_nhds.mpr h.inlet,h.unit.eventually (by simp),
    hc.eventually (lt_mem_nhds (hi.iff_dot.mp h.path))] with z hz hu ht
  exact ⟨hz,hz.self_of_nhds.iff_dot.mpr ht,hu⟩

lemma speed_pos : 0 < b.speedIn c x := by
  have hi := h.inlet.self_of_nhds
  exact Chart.entry_pos hi.valid.choose_spec.1.ready.ratio hi.range h.path

lemma cost (θ : ℝ) (hc : 0 < c) :
    DifferentiableAt ℝ (fun t => b.cost c (shift x.1 θ t) (x.1.m*x.2) 1) 0 := by
  have hi := h.inlet.self_of_nhds
  exact (cost_law hc hi.valid.choose_spec.1.ready.ratio hi.range h.path θ).1.differentiableAt

lemma partial_eq (θ d : ℝ) (hc : 0 < c) :
    paramD (W.J c d (fixedV v)) θ x =
      d*deriv (fun t => b.cost c (shift x.1 θ t) (x.1.m*x.2) 1) 0 -
      d*paramD (logUnit W c v) θ x +
      d*(paramD (b.speedIn c) θ x/b.speedIn c x) := by
  have hi := h.inlet.self_of_nhds
  have hu := partial_law (h.unit.differentiableAt one_ne_zero) θ
  have hp := partial_law ((b.speedIn_c c (p := x.1) hi.pos.le).differentiableAt (by simp)) θ
  have he : (b.speedIn c ∘ slide x θ) 0 = b.speedIn c x := by simp
  have hh := hp.log (he.trans_ne h.speed_pos.ne')
  rw [he] at hh
  have hl := (((h.cost θ hc).hasDerivAt.const_mul d).sub (hu.const_mul d)).add (hh.const_mul d)
  have hj := partial_law (hi.J_diff d h.path) θ
  apply hj.unique
  refine hl.congr_of_eventuallyEq ?_
  have ht : Tendsto (slide x θ) (𝓝 0) (𝓝 x) := by
    simpa only [slide_zero] using (slide_d x θ).continuousAt.tendsto
  filter_upwards [ht.eventually h.near] with t ht'
  simp only [Function.comp_apply,ht'.inlet.self_of_nhds.J_exact d ht'.path,Pi.add_apply,Pi.sub_apply]
  simp only [slide,shift_m]

end ClearInlet
end CrossZero.Cusp
