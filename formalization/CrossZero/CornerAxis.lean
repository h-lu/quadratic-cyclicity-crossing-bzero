module

public import CrossZero.CornerZeros

@[expose] public section

/-! Vanishing on the full accessible centre locus. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Corner
open Horizontal Fiber Saddle
variable {c s t u v a w κ y : ℝ} {p : Settings} {x : Family} {z : Zoom}

variable {K : Set BasePoint} {N : ℕ} {b : Chart K (8+1)}
  {W : Weight b (N+1)} {M : ℝ}
open Peak (atTime)

open Center
open Peak (onAxis zoom_onAxis adjustTime)
namespace Pair
variable (h : Pair W c v)
variable {l τ β : ℝ} {i : Slice}

lemma axis_t (c : ℝ) : Tendsto (onAxis c) (𝓝 mid) (𝓝 ((0:ℝ),profile 1 0 0 0,0)) :=
  (chartZ_limit c 1 0 0 0 0).comp (f := fun x : Slice => (((x,0),0),0))
    (((tendsto_id.prodMk_nhds tendsto_const_nhds).prodMk_nhds
      tendsto_const_nhds).prodMk_nhds tendsto_const_nhds)

lemma H₁_axis : ∀ᶠ i in 𝓝 mid, h.live (axis c i) → h.H₁ (onAxis c i) = 0 := by
  filter_upwards [h.central,h.ρ_axis,(axis_t c).eventually
    (h.track (p := profile 1 0 0 0) rfl rfl rfl),(to_axis c).eventually h.atten]
    with i hc hr ht ha hm
  have he := zoom_onAxis c i
  obtain ⟨ho,_,hd⟩ := hc hm
  have hh : h.valid (onAxis c i) := by
    rw [valid,allowed,← actual_zoom,he]
    exact ⟨⟨hm.1,hm⟩,ho⟩
  obtain ⟨k,hk,_,hk'⟩ := ht hh
  have hv : deriv ((UpperArc.field c (onAxis c i)).D 1) (h.Q (zoom (onAxis c i))) =
      k (onAxis c i).2.2 * h.num (onAxis c i) := hk'.self_of_nhds
  rw [← actual_zoom,he,(hd 1).deriv_eq,deriv_const,h.decompose,hr hm.1,neg_zero,zero_mul,
    zero_add] at hv
  have hp : 0 < h.η (onAxis c i) := by rw [η,he];exact (ha hm.2).1
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hv.symm).resolve_left hk.ne')).resolve_left hp.ne'

lemma edge_axis : ∀ᶠ i in 𝓝 mid, i.1 ∈ cone → (axis c i).1.k < 0 →
    h.edgeValue (onAxis c i) = 0 := by
  filter_upwards [h.edge_zero,(to_axis c).fst_nhds.eventually h.e.signed,
    (to_axis c).fst_nhds.eventually h.e.measure_pos] with i hi he hp hm hk
  apply hi hm
  rw [edgeTime,zoom_onAxis]
  have hh : 0 < h.e.τ (axis c i).1*h.e.measure (axis c i).1 := he ▸ neg_pos.mpr hk
  exact (mul_pos_iff_of_pos_right hp).mp hh

end Pair
end CrossZero.UpperArc.Corner
