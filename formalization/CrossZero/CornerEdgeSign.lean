module

public import CrossZero.CornerEdgeDelta

@[expose] public section

/-! For a positive moving root the constant term vanishes exactly
on the centre. The remaining coefficient of the endpoint is negative. -/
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
open Pole (lin quad rest split_axes axisSlice)
namespace Pair
variable (h : Pair W c v) {G₀ A₀ : ℝ} {y : Data}
variable {q : Signal} {R : Signal → ℝ} {n : ℕ}

def projectY (y : Data) : Data := (((y.1.1.1,0),0),0)
lemma projectY_t (G A : ℝ) : Tendsto projectY (𝓝 (seed G A)) (𝓝 (seed 0 0)) :=
  (((seed_i G A).prodMk_nhds tendsto_const_nhds).prodMk_nhds
    tendsto_const_nhds).prodMk_nhds tendsto_const_nhds

lemma edge_rest (G A : ℝ) : ∀ᶠ y in 𝓝 (seed G A), 0 < rad y.1 → K₀ y < 0 →
    rest h.edgeDelta y = 0 := by
  filter_upwards [(projectY_t G A).eventually (h.delta_formula 0 0),
    (seed_i G A).eventually h.edge_axis] with y he hh hy hk
  have hv : h.edgeValue (chartZ c (projectY y)) = 0 := hh hy hk
  change h.edgeValue (chartZ c (projectY y)) = 0*_ + -K₀ y*rest h.edgeDelta y at he
  rw [hv,zero_mul,zero_add] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (neg_pos.mpr hk).ne'

def signedUnit (q : Signal) :=
  leading₀ c q.2 + -K₀ q.2*coeffG h.edgeDelta q

lemma edge_expansion (G A : ℝ) :
    ∀ᶠ q in 𝓝 (ref G A), h.Solves q.2 q.1 → 0 < rad q.2.1 → K₀ q.2 < 0 →
      h.edgeValue (viewZ c q) = q.2.1.1.2*h.signedUnit q +
        (-K₀ q.2)*h.R₀ q.2*coeffR h.edgeDelta q := by
  have ht : Tendsto (@Prod.snd Mix Data) (𝓝 (ref G A)) (𝓝 (seed G A)) :=
    continuousAt_snd.tendsto
  filter_upwards [ht.eventually (h.delta_formula G A),ht.eventually (h.edge_rest G A)]
    with q hh he hs hr hk
  rw [viewZ,hh,hs.split (he hr hk),signedUnit]
  ring

lemma unit_sign (G A : ℝ) :
    ∀ᶠ q in 𝓝 (ref G A), 0 < leading₀ c q.2 ∧ 0 < h.signedUnit q ∧ coeffR h.edgeDelta q < 0 := by
  have hf := h.edge_affine
  have hp := (leading₀_c c G A).continuousAt.comp (x := ref G A)
    (f := @Prod.snd Mix Data) continuousAt_snd
  have hc : ContinuousAt h.signedUnit (ref G A) :=
    hp.add ((((K₀_c (n := 1)).continuous.continuousAt.comp
      (f := @Prod.snd Mix Data) continuousAt_snd).neg).mul (hf.factor_c G A).2.continuousAt)
  have hu : h.signedUnit (ref G A) = 1 := by
    simp only [signedUnit,ref,leading₀0,K₀0,neg_zero,zero_mul,add_zero]
  exact (hp.eventually (lt_mem_nhds ((leading₀0 c G A).trans_gt one_pos))).and
    ((hc.eventually (lt_mem_nhds (hu.trans_gt one_pos))).and
    ((hf.factor_c G A).1.continuousAt.eventually
      (gt_mem_nhds ((hf.valueR G A).trans_lt (neg_neg_of_pos h.f.positive)))))

end Pair
end CrossZero.UpperArc.Corner
