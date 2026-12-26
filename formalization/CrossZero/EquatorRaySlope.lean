module

public import CrossZero.EquatorRay

@[expose] public section

/-! Extension of the derivative test to the corner of reciprocal
height and lower scale. In particular the tilt coefficient survives
when all three odd coordinates tend to zero together. -/
noncomputable section
open Set Filter Topology Real
open scoped ContDiff
namespace CrossZero.UpperArc.Equator
open Horizontal Saddle
variable {a c v M s : ℝ} {K : Set BasePoint} {N : ℕ}
    {b : Chart K (8+1)} {w : Weight b (N+1)} {p : Settings} {x : Family}
variable {z : Zoom}
variable {f : Leg w c v a} {g : Leg w c v (-a)}
open Center
variable {A G α k : ℝ}
open Peak (twist untwist twist_c twist_zero twist_cancel)
variable {ι : Type*} {F : Filter ι} {Z : ι → Zoom} {ρ : ι → ℝ} {j r β : ℝ}

lemma slope_limit (ha : |a| < 2) :
    Tendsto (fun s : ℝ => slopeS a 1 (1/s)) (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨_,_,_,_,h⟩ := pair ha 0
  obtain ⟨_,hh⟩ := h.exists
  obtain ⟨_,f,g,_⟩ := hh.2.exists
  obtain ⟨S,hS,⟨_,_,hs⟩,he⟩ := f.toProfile.slope g.toProfile
  have ht := (hs.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' he
  rwa [hS] at ht

variable (f g)

lemma H_zero (hm : f.U = g.U) (z : Zoom) (hz : revZ z = z) : H f g z = 0 := by
  have he (t : ℝ) : (numerator f g ∘ moveTime) ((putTime z).1,t) = 0 :=
    symmetric_num f g hm (congrArg (fun z : Zoom => (z.1,z.2.1,t)) hz)
  have hd : Fiber.divide (numerator f g ∘ moveTime) (putTime z) = 0 :=
    Fiber.divide_zero (p := (putTime z).1) (t := z.2.2) (Eventually.of_forall he) (he _)
  rw [H,hd,zero_div]

lemma ray_value (ha : |a| < 2) (β : ℝ) :
    ∀ᶠ y : Plane in 𝓝 (a,β), H f g (ray y.1 y.2) = -y.1 := by
  have hd := H_c f g (p := large a β) rfl rfl rfl
  have ht : ContinuousAt (fun y : Plane => ray y.1 y.2) (a,β) := by
    unfold ray large;fun_prop
  have hu : ContinuousAt (fun y : Plane => (y.1,(0:ℝ))) (a,β) := by fun_prop
  filter_upwards [ht.eventually (hd.eventually (by simp)),
    hu.eventually (eventually_eventually_nhds.mpr (large_face f g)),
    continuousAt_fst.abs.eventually (gt_mem_nhds ha)] with y h₁ h₂ h₃
  have hq : Tendsto (fun t : ℝ => ((0:ℝ),large y.1 y.2,t)) (𝓝[>] 0) (𝓝 (ray y.1 y.2)) :=
    tendsto_nhdsWithin_of_tendsto_nhds
      (continuousAt_const.prodMk (continuousAt_const.prodMk continuousAt_id))
  have hp : Tendsto (fun t : ℝ => (y.1,t)) (𝓝[>] 0) (𝓝 (y.1,0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (continuousAt_const.prodMk continuousAt_id)
  have he := (slope_limit h₃).const_mul (-y.1)
  rw [mul_one] at he
  apply tendsto_nhds_unique_of_eventuallyEq (h₁.continuousAt.tendsto.comp hq) he
  filter_upwards [hp.eventually h₂,self_mem_nhdsWithin] with t ht' hv
  exact ht' hv y.2

lemma relative_H (ha : |a| < 2) (hm : a = 0 → f.U = g.U)
    (ht : Tendsto (fun i => untwist (Z i) (ρ i)) F (𝓝 (ray 1 β)))
    (hρ : Tendsto ρ F (𝓝 a)) (hp : ∀ᶠ i in F, ρ i ≠ 0) :
    Tendsto (fun i => H f g (Z i)/ρ i) F (𝓝 (-1)) := by
  refine ray_limit (D := H f g) (C := fun _ => -1) ht hρ hp ?_
    (fun h => H_zero f g (hm h)) continuousAt_const ?_
  · rw [one_mul]
    exact (H_c f g (p := large a (β*a)) rfl rfl rfl).of_le (by norm_num)
  have hc : ContinuousAt (fun t => (t,β*t)) a := by fun_prop
  filter_upwards [hc.eventually (ray_value f g ha (β*a))] with t ht'
  rw [one_mul,ht',mul_neg,mul_one]

end CrossZero.UpperArc.Equator
