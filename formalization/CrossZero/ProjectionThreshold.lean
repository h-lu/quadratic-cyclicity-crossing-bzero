module

public import CrossZero.CornerComplete
public import CrossZero.ProjectionWindow

@[expose] public section

/-! The sign at reciprocal height zero, without choosing a branch
of a square root. The positive decay rate selects the smaller root. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Corner
open Horizontal Fiber Saddle
variable {c s t u v a w κ y : ℝ} {p : Settings} {x : Family} {z : Zoom}
variable {K : Set BasePoint} {N : ℕ} {b : Chart K (8+1)}
  {W : Weight b (N+1)} {M : ℝ}
open Peak (atTime)

lemma threshold {B k α X : ℝ} (hc : 0 < 1-B) (hd : 0 < 1+2*B) (ha : 0 < α)
    (hx : (1-B)*X^2-X+k = 0) (he : 0 < 1-2*(1-B)*X) :
    X/(1-2*(1-B)*X)-B/(1-B) < 0 ↔ α^2*k < kInf B α := by
  have hp : 0 < 1+B-(1+2*B)*(1-B)*X := by
    linarith only [mul_pos hd he]
  rw [sub_neg,div_lt_div_iff₀ he hc,kInf,lt_div_iff₀ (mul_pos hc (sq_pos_of_pos hd))]
  rw [← sub_pos,← sub_pos (b := α^2*k*((1-B)*(1+2*B)^2))]
  have h : B*(1+B)*α^2-α^2*k*((1-B)*(1+2*B)^2) =
      (B*(1-2*(1-B)*X)-X*(1-B)) * ((1+B-(1+2*B)*(1-B)*X)*α^2) := by
    linear_combination -(1-B)*(1+2*B)^2*α^2*hx
  rw [h,mul_pos_iff_of_pos_right (mul_pos hp (sq_pos_of_pos ha))]

namespace Pair
variable (h : Pair W c v)

lemma initial : ∀ᶠ p in 𝓝 origin, h.d.E (p,0) = 0 ∧ h.E (p,0) = 1 ∧
    h.lrate (p,0) = h.r.g.curve (p,0) / h.r.g.decay (p,0) := by
  have ht : Tendsto (fun p : Settings => (p,(0:ℝ))) (𝓝 origin) (𝓝 tip) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [ht.eventually h.d.law,h.e.factor] with p he hh
  have hd : h.d.E (p,0) = 0 := he.symm.trans (by simp [End.M])
  refine ⟨hd,by simp [E,dl,dr,m,End.M,hd],?_⟩
  simp only [lrate,V,End.j,zero_mul,zero_div,add_zero,mul_one,Graph.curve,hh 0]
  ring

lemma graph_at_zero : ∀ᶠ p in 𝓝 origin, p.a = 1 →
    let X := h.r.g.curve (p,0)
    let B := Peak.B c p
    0 < 1-B ∧ 0 < 1+2*B ∧ (1-B)*X^2-X+p.k = 0 ∧
      h.r.g.decay (p,0) = 1-2*(1-B)*X ∧ 0 < h.r.g.decay (p,0) := by
  have ht : Tendsto (fun p : Settings => (p,(0:ℝ))) (𝓝 origin) (𝓝 tip) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have hB : Tendsto (Peak.B c) (𝓝 origin) (𝓝 0) := by
    simpa [Peak.B,origin,atLimit,Settings.g] using
      (show Continuous (Peak.B c) by unfold Peak.B Settings.g;fun_prop).tendsto origin
  filter_upwards [ht.eventually h.r.g.tangent,ht.eventually (h.e.positive h.r.g),
    hB.eventually (Ioo_mem_nhds (by norm_num : (-1:ℝ)/2 < 0) zero_lt_one)]
    with p hp hd hb ha
  refine ⟨sub_pos.mpr hb.2,by linarith [hb.1],?_,?_,hd.2.1⟩
  · simpa [Corner.G,C,H,Equator.force,Corner.A,ha] using hp.symm
  simp [Graph.decay,Corner.A,C,ha]

lemma initial_zoom : ∀ᶠ p in 𝓝 origin, ∀ z : Zoom, (zoom z).1 = p → p.a = 1 →
    0 < p.m → h.η (atTime z 0) = 0 ∧
      (h.G (atTime z 0) < 0 ↔ (UpperArc.field c z).k <
        kInf (UpperArc.field c z).B (UpperArc.field c z).α) := by
  filter_upwards [h.initial,h.graph_at_zero] with p ⟨h₁,h₂,h₃⟩ hg z hz ha hm
  obtain ⟨hc,hd,hx,he,hp⟩ := hg ha
  rw [he] at hp
  have ht := Corner.threshold hc hd (mul_pos h.scale hm) hx hp
  have hB : scaleD c z*z.2.1.g = Peak.B c p := by
    rw [← hz]
    exact congrArg Params.B (actual_zoom c z).symm
  rw [← actual_zoom,hz]
  have he' : zoom (atTime z 0) = (p,0) := Prod.ext hz rfl
  refine ⟨by rw [η,he'];exact h₁,?_⟩
  rw [G,he',h₃,h₂,mul_one,h.begin_value,show scaleD c (atTime z 0) = scaleD c z from rfl,
    edgeFactor,← mul_assoc,hB,← div_eq_mul_inv,he]
  change _ ↔ (c*p.m)^2*p.k < kInf (Peak.B c p) (c*p.m*p.a)
  rwa [ha,mul_one]

end Pair
end CrossZero.UpperArc.Corner
