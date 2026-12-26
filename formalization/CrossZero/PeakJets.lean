module

public import CrossZero.PeakRates

@[expose] public section

/-! Moving velocities through the inverse by differentiating
the exact local identities. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero
namespace Fiber.Jet
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma through_inverse {f : E → F} {g : F → E} {x v : E} {w : F}
    (h : Jet f x v w) (hg : DifferentiableAt ℝ g (f x)) (he : ∀ᶠ y in 𝓝 x, g (f y) = y) :
    Jet g (f x) w v := by
  have h₁ := (of_has hg.hasFDerivAt w).comp h
  have h₂ : (fun t => g (f t)) =ᶠ[𝓝 x] (fun t => t) := he
  exact (of_has hg.hasFDerivAt w).change
    (h₁.eq.symm.trans (by rw [h₂.fderiv_eq];exact (identity x v).eq))

lemma last {f : E × ℝ → ℝ} {p : E} {x v : ℝ} (hf : DifferentiableAt ℝ f (p,x)) :
    Jet f (p,x) (0,v) (Saddle.lastD f (p,x)*v) := by
  have hd := (hf.hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_const x p).prodMk (hasDerivAt_id' x))).deriv
  have h : Saddle.lastD f (p,x) = fderiv ℝ f (p,x) (0,1) := hd
  exact ⟨hf,by rw [h,show ((0:E),v) = v • ((0:E),(1:ℝ)) by simp,map_smul,smul_eq_mul,mul_comm]⟩

end Fiber.Jet
namespace UpperArc.Peak
open Horizontal Fiber
variable {a c : ℝ} {e : Cap c a}

def Cap.velocity (e : Cap c a) (z : Node) : Node := (0,z.2.2,e.acc z.1 z.2.1 z.2.2)

namespace Wings
variable (u : Wings e)

def push (z : Node) : Node :=
  (0,u.growth z*(u.rect z).2.1,-u.fall z*(u.rect z).2.2)

lemma jet : ∀ᶠ z in 𝓝 (tip a), Jet u.rect z (e.velocity z) (u.push z) := by
  have ht : Tendsto footY (𝓝 (tip a)) (𝓝 (ref a,0)) := (footY_c (n := 1)).continuous.continuousAt
  filter_upwards [u.laws,ht.eventually (u.right.smooth.eventually (by simp)),
    ht.eventually (u.left.smooth.eventually (by simp))] with z hz hf hg
  have hi := Jet.identity z (e.velocity z)
  have hh : Jet footY z (e.velocity z) (0,z.2.2) := hi.fst.prod hi.snd.fst
  have hf' := (Jet.last (p := z.1) (x := z.2.1) (hf.differentiableAt (by norm_num))).comp (f := footY) (x := z) hh
  have hg' := (Jet.last (p := z.1) (x := z.2.1) (hg.differentiableAt (by norm_num))).comp (f := footY) (x := z) hh
  exact hi.fst.prod (((hi.snd.snd.sub hg').change hz.1).prod ((hf'.sub hi.snd.snd).change hz.2))

end Wings

namespace Frame
variable (u : Frame e)

def direction (z : Node) : Node := (0,z.2.1,-u.rate z*z.2.2)

lemma jet : ∀ᶠ z in 𝓝 (tip a), Jet u.back z (u.direction z) ((u.clock z)⁻¹ • e.velocity (u.back z)) := by
  filter_upwards [u.back_t.eventually u.toWings.jet,u.forward,u.back_c.eventually (by simp),
    u.back_t.eventually (eventually_eventually_nhds.mpr u.backward),
    u.clock_c.continuousAt.eventually (lt_mem_nhds (u.clock0.trans_gt (pos_pos a)))]
      with z hj he hc hb hp
  have hd : DifferentiableAt ℝ u.back (u.rect (u.back z)) := by rw [he];exact hc.differentiableAt (by simp)
  have hi := hj.through_inverse hd hb
  rw [he] at hi
  have ha : u.direction z = (u.clock z)⁻¹ • u.push (u.back z) := by
    rw [direction,Wings.push,he,rate,clock]
    have hn : 0 < u.growth (u.back z) := hp
    simp only [Prod.smul_mk,smul_zero,smul_eq_mul,inv_mul_cancel_left₀ hn.ne']
    simp only [Prod.mk.injEq,true_and]
    field_simp
  rw [ha]
  exact ⟨hi.diff,by rw [map_smul,hi.eq]⟩

end Frame
end UpperArc.Peak
end CrossZero
