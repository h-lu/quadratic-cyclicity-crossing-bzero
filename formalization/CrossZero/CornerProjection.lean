module

public import CrossZero.CornerRates

@[expose] public section

/-! The strong projection, in the physical reciprocal coordinate. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Corner
open Horizontal Fiber Saddle
variable {c s t u v a w κ y : ℝ} {p : Settings} {x : Family} {z : Plane}

namespace Graph
variable (g : Graph c)

def unscale (z : Lift) : Bundle := (origin+z.1.2,z.1.1*z.2.1,z.2.2)

lemma unscale_jet (z : Lift) :
    Jet unscale z (velocity (reduced g.rates) id z) (g.model (unscale z)) := by
  have hi := Jet.identity z (velocity (reduced g.rates) id z)
  refine (((Jet.const _ _ origin).add hi.fst.snd).prod
    ((hi.fst.fst.mul hi.snd.fst).prod hi.snd.snd)).change ?_
  simp only [velocity,model,unscale,reduced,rates,arg,id_eq,Prod.snd_zero,
    Prod.fst_zero,smul_eq_mul,zero_mul,mul_zero,add_zero,_root_.sub_zero]
  rw [mul_left_comm z.1.1,mul_comm (g.curve _)]

lemma unscale_change (hκ : 0 < κ) (b : Lift → Plane) (x : Bundle) :
    unscale (change move b (g.scaledX κ x)) = g.flatten (b ∘ g.scaledX κ) x := by
  simp only [unscale,change,project,normal,move,flatten,Function.comp_apply,scaledX,par,
    add_sub_cancel,← mul_assoc,mul_div_cancel₀ _ hκ.ne']

structure Correction (g : Graph c) where
  b : Bundle → Plane
  smooth : ContDiff ℝ 17 b
  fixed : ∀ x : Family, b (x.1,x.2,g.curve x) = 0
  law : ∀ᶠ x in 𝓝 zeroX, Jet (g.flatten b) x (field c x) (g.model (g.flatten b x))

theorem correction : Nonempty (Correction g) := by
  obtain ⟨b,hb⟩ := g.compact_rates.projection isCompact_Icc action
  have ht : Tendsto (fun r : ℝ => ((r,(0:Settings)),(0:ℝ))) (𝓝[>] 0) (𝓝 0) :=
    (show ContinuousAt (fun r : ℝ => ((r,(0:Settings)),(0:ℝ))) 0 by fun_prop).continuousWithinAt
  obtain ⟨κ,hκ,h⟩ := (eventually_mem_nhdsWithin.and
    (ht.eventually (eventually_eventually_nhds.mpr hb.law))).exists
  change 0 < κ at hκ
  have hh := g.scaled_c κ
  refine ⟨⟨b ∘ g.scaledX κ,hb.smooth.comp (hh.of_le (by norm_num)),?_,?_⟩⟩
  · intro x
    simp [scaledX,delta,position,hb.on_base]
  have hs : Tendsto (g.scaledX κ) (𝓝 zeroX) (𝓝 ((κ,0),0,0)) := by
    have he : g.scaledX κ zeroX = ((κ,0),0,0) := by
      rw [scaledX,g.delta0];simp [par]
    exact he ▸ hh.continuous.tendsto zeroX
  filter_upwards [g.scaled_jet hκ,(hs.fst_nhds.prodMk_nhds hs.snd_nhds.snd_nhds).eventually h,
    hs.snd_nhds.fst_nhds.eventually (show box ∈ 𝓝 0 from Icc_mem_nhds
      (by norm_num) (by norm_num))] with x hx hz hy
  have hd := (g.unscale_jet _).comp (x := x) (f := fun z => change move b (g.scaledX κ z))
    ((hz _ hy).comp (x := x) (f := g.scaledX κ) hx)
  simpa only [g.unscale_change hκ] using hd

end Graph
end CrossZero.UpperArc.Corner
