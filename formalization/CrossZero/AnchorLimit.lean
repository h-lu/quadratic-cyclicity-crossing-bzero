module

public import CrossZero.AnchorMap

@[expose] public section

/-! Limits uniform over the time band follow from arbitrary convergent
selections of the bounded parameter β. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Cusp.Anchor
open Horizontal UpperArc UpperArc.Peak
open Transition (uL uR L_pos R_pos μ)
variable {β γ h s t l u δ ε M : ℝ} {p : Settings} {z : Zoom}
  {ι : Type*} {F : Filter ι} {Z : ι → Zoom} {T H B D : ι → ℝ}
variable {B₀ : ℝ} {N J : ℕ} {b : Chart (outer B₀) (8+1)} {w : Weight b (N+1)}
  {c v a : ℝ} {f : Shot w c v 1 J} {g : Shot w c v (-1) J}
open Mixed
variable {σ : Space → ℝ} {x : Plane} {n : ℕ}
variable {y : ι → Plane}

structure InBand (F : Filter ι) (H : ι → ℝ) (y : ι → Plane) (β : ℝ) (n : ℕ) : Prop where
  scale : Tendsto H F (𝓝[>] 0)
  beta : Tendsto (fun i => (y i).2) F (𝓝 β)
  time : ∀ᶠ i in F, (y i).1 ∈ band n (H i)
  pos : 0 < n

namespace InBand
variable (e : InBand F H y β n)
include e

lemma small : Tendsto H F (𝓝 0) := tendsto_nhdsWithin_iff.mp e.scale |>.1

lemma positive : ∀ᶠ i in F, 0 < H i := e.scale.eventually self_mem_nhdsWithin

lemma limit : Tendsto (fun i => (y i).1) F (𝓝 0) := by
  have ht := e.small.pow 3
  rw [zero_pow (by decide : (3:ℕ) ≠ 0)] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' ht ((last_limit e.pos).comp e.small)
    (e.time.mono fun _ hh => hh.1) (e.time.mono fun _ hh => hh.2)

lemma coord (c : ℝ) : Tendsto (fun i => input c (H i) (y i)) F (𝓝 0) := by
  have hr := e.small.div_const c
  rw [zero_div] at hr
  have ht := hr.mul e.beta
  rw [zero_mul] at ht
  exact hr.prodMk_nhds (e.limit.prodMk_nhds ht)

lemma delta (a : Graph f g σ) : Tendsto (fun i => σ (input c (H i) (y i))) F (𝓝 0) := by
  have ht := a.smooth.continuousAt.tendsto.comp (e.coord c)
  rw [a.zero] at ht
  exact ht

lemma fields (a : Graph f g σ) : Tendsto (fun i => P c σ (H i) (y i)) F (𝓝 0) := by
  have hk := (e.small.pow 2).neg
  rw [zero_pow (by decide : (2:ℕ) ≠ 0),neg_zero] at hk
  have hb := e.small.mul e.beta
  rw [zero_mul] at hb
  exact tendsto_const_nhds.prodMk_nhds (hk.prodMk_nhds (e.small.prodMk_nhds
    (hb.prodMk_nhds (e.delta a))))

lemma approach (a : Graph f g σ) :
    Approach F (fun i => pack c σ (H i) (y i)) (face β) := by
  have hr := e.small.div_const c
  rw [zero_div] at hr
  refine ⟨rfl,rfl,rfl,hr.prodMk_nhds ((tendsto_const_nhds.prodMk_nhds
    ((tendsto_const_nhds.prodMk_nhds e.beta).prodMk_nhds
      (tendsto_const_nhds.prodMk_nhds (e.delta a)))).prodMk_nhds e.limit),?_⟩
  filter_upwards [e.positive,e.time] with i hh hi
  exact ⟨div_pos hh f.exit.scale,rfl,(pow_pos hh 3).trans_le hi.1⟩

lemma bounded (a : Graph f g σ) :
    moderate c F (fun i => pack c σ (H i) (y i)) := by
  apply moderate_of_cube c (e.approach a).lim
  filter_upwards [e.positive,e.time] with i hh hi
  change 0 < c*(H i/c) ∧ (c*(H i/c))^3 ≤ (y i).1
  rw [mul_div_cancel₀ _ f.exit.scale.ne']
  exact ⟨hh,hi.1⟩

lemma comparison (a : Graph f g σ) (hM : Fits B₀ 1 (-1)) (hb : β ∈ domain) :
    Tendsto (fun i => H i ^ 2 * eqD f σ (H i) (y i)) F (𝓝 (difference β)) :=
  ((e.approach a).comparison f g hM hb (e.bounded a)).congr
    fun _ => pack_D f σ _ _

end InBand
end CrossZero.Cusp.Anchor
