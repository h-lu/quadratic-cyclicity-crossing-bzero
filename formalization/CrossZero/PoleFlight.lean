module

public import CrossZero.PoleRate

@[expose] public section

/-! A positive reparametrization realizes a radial transit as an
orbit segment in the original plane, entirely in q>1. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Pole
open Horizontal Fiber Equator
open Saddle hiding ref tip
variable {a c l u s t v τ β : ℝ} {p : Settings} {z : Plane} {x : Family}
variable {r : Root c a l}

def safe (c : ℝ) (p : Settings) (t : ℝ) := 0 < slope c p ∧ p.k = slope c p*H c p ∧
    (c*p.m)^2*(slope c p*t) < 1-t

lemma safe_near (c a : ℝ) : ∀ᶠ x in 𝓝 (tip a), safe c x.1 x.2 := by
  have hm : ContinuousAt (fun x : Family => (c*x.1.m)^2) (tip a) := by unfold Settings.m;fun_prop
  have hs : ContinuousAt (fun x : Family => slope c x.1) (tip a) :=
    (slope_c c a 1).continuousAt.comp (x := tip a) (f := Prod.fst) continuousAt_fst
  have hh : (c*(tip a).1.m)^2*(slope c (tip a).1*(tip a).2) < 1-(tip a).2 := by simp [tip]
  filter_upwards [continuousAt_fst.eventually (slope_ok c a),
    (hm.mul (hs.mul continuousAt_snd)).eventually_lt (continuousAt_const.sub continuousAt_snd) hh]
    with x hx he
  exact ⟨hx.1,hx.2,he⟩

lemma trace {Z : ℝ → Plane} {w : ℝ → ℝ} (hc : 0 < c) (hm : 0 < p.m)
    (he : ∀ s ∈ Icc (0:ℝ) 1, safe c p (Z s).1 ∧ 0 < (Z s).1 ∧ 0 < w s ∧
      ContinuousAt w s ∧ HasDerivAt Z (w s • rhs c p (Z s)) s) :
    Above (p.actual c).field (readOut c p (Z 0)) (readOut c p (Z 1)) := by
  let W := fun s => w s*(slope c p*(Z s).1)*(c*p.m)
  let γ := fun s => readOut c p (Z s)
  have hp (s) (hs : s ∈ Icc (0:ℝ) 1) : 0 < W s := by
    obtain ⟨hs,ht,hw,_⟩ := he s hs
    exact mul_pos (mul_pos hw (mul_pos hs.1 ht)) (mul_pos hc hm)
  have hw : ContinuousOn W (Icc 0 1) := by
    intro s hs
    obtain ⟨_,_,_,hw,hz⟩ := he s hs
    exact ((hw.mul (continuousAt_const.mul hz.continuousAt.fst)).mul continuousAt_const).continuousWithinAt
  have hd (s) (hs : s ∈ Icc (0:ℝ) 1) : HasDerivAt γ (W s • (p.actual c).field.eval (γ s)) s := by
    obtain ⟨hs,ht,_,_,hz⟩ := he s hs
    exact (Pole.read_jet hc hm hs.2.1 hs.1 ht (w s)).along hz
  obtain ⟨R,hR,η,hη,h₀,h₁,hu⟩ := Saddle.reclock hp hw hd
  refine ⟨R,hR,η,hη,h₀,h₁,?_⟩
  intro t ht
  obtain ⟨s,hs,h⟩ := hu t ht
  obtain ⟨hs,ht,_⟩ := he s hs
  rw [h]
  unfold γ readOut
  rw [original_q,one_lt_div (pow_pos (mul_pos hc hm) 2)]
  exact (lt_div_iff₀ (mul_pos hs.1 ht)).mpr hs.2.2

namespace Branch
variable (g : Branch r)

def region (y : Node) := safe c y.1 y.2.1 ∧ 0 < g.den y ∧ ContinuousAt g.den y ∧
    HasDerivAt (fun t => g.g (y.1,t)) (lastD g.g (proj y)) y.2.1 ∧
    (lastD g.g (proj y)*y.2.1+g.rate y*y.2.2)*g.den y = move c y.1 y.2.1 (g.angle y)
def lift (p : Settings) (z : Plane) := readOut c p (z.1,g.angle (p,z))

lemma region_near : ∀ᶠ y in 𝓝 (center a), g.region y := by
  have ht : Tendsto proj (𝓝 (center a)) (𝓝 (tip a)) := (proj_c (n := 1)).continuous.continuousAt
  filter_upwards [ht.eventually (safe_near c a),ht.eventually (g.smooth.eventually (by simp)),
    ht.eventually g.ode,g.den_c.continuousAt.eventually (lt_mem_nhds
      (g.den0.trans_gt (one_div_pos.mpr r.ray.pos))),g.den_c.eventually (by simp)]
    with y hs hc he hd hu
  exact ⟨hs,hd,hu.continuousAt,lastD_eq (n := 15) hc,g.balance hd he⟩

theorem flight {x y : Plane} (hc : 0 < c) (hm : 0 < p.m)
    (h : Ramified.Flight g.rate g.region p x y) :
    Above (p.actual c).field (g.lift p x) (g.lift p y) := by
  obtain ⟨t,u,k,rfl,rfl,hh⟩ := h
  let z := fun s => (p,t s,u s)
  let Z := fun s => (t s,g.angle (z s))
  let w := fun s => k s/g.den (z s)
  refine trace (Z := Z) (w := w) hc hm ?_
  intro s hs
  obtain ⟨ht,_,hk,hk',⟨hsafe,hd,hd',hg,he⟩,ht',hu'⟩ := hh s hs
  have hz : ContinuousAt z s := continuousAt_const.prodMk (ht'.continuousAt.prodMk hu'.continuousAt)
  refine ⟨hsafe,ht,div_pos hk hd,hk'.div (hd'.comp (f := z) hz) hd.ne',?_⟩
  refine (ht'.prodMk ((hg.comp s ht').sub hu')).congr_deriv ?_
  change (_,_) = (k s/g.den (z s)) • (t s*g.den (z s),move c p (t s) (g.angle (z s)))
  change (lastD g.g (proj (z s))*t s+g.rate (z s)*u s)*g.den (z s) = _ at he
  rw [← he]
  simp only [Prod.smul_mk,smul_eq_mul,Prod.mk.injEq]
  change 0 < g.den (z s) at hd
  constructor <;> field_simp
  ring

end Branch
end CrossZero.UpperArc.Pole
