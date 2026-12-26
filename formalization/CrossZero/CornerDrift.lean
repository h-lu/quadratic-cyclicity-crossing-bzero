module

public import CrossZero.CornerDivision
public import CrossZero.CornerReduction

@[expose] public section

/-! Uniform relative flatness at every actual closure in the
corner, including the unbounded lower coefficient regimes. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Corner
open Horizontal Fiber Saddle
variable {c s t u v a w κ y : ℝ} {p : Settings} {x : Family} {z : Plane}

variable {K : Set BasePoint} {N : ℕ} {b : Chart K (8+1)}
  {W : Weight b (N+1)} {M : ℝ}
open Center
variable {l τ β : ℝ} {i : Triangle.Info} {s₀ : Slice}

namespace Pair
variable {W' : Weight b (N+2)} (h : Pair W' c v)

lemma relative :
    ∀ᶠ x in 𝓝 tip, h.live x → (x.1.actual c).root (h.Q x) →
      |x.1.δ| ≤ (c*x.1.m)^N * (x.1.actual c).phaseDefect := by
  obtain ⟨R,hR,he⟩ := h.power
  have hg : ∀ᶠ y in 𝓝 mid, h.live (axis c y) → R (axis c y) = 0 := by
    filter_upwards [h.vanish] with y hp hm
    have hz := hp hm
    rw [he] at hz
    exact (mul_eq_zero.mp hz).resolve_left
      (pow_ne_zero _ (show 0 < (axis c y).1.m from hm.1).ne')
  obtain ⟨A,G,D,hA,hG,hD,hf⟩ := h.composition (hR.of_le (by norm_num)) hg
  obtain ⟨hc,hp⟩ := h.shift_c
  let L (x : Family) := shift b c x+x.1.m^(N+2)*D x
  have hl : ContinuousAt L tip := hc.add ((continuousAt_fst.fst.fst.pow _).mul hD)
  have hl' : 0 < L tip := by
    simpa only [L,tip,origin,m_limit,zero_pow (by omega : N+2 ≠ 0),zero_mul,add_zero] using hp
  filter_upwards [drift_near h.scale N hl hA hG hl',hf,h.split]
    with x hd h₁ h₂ hm ho
  have hz := ho.2.2
  apply hd hm.1
  rw [h₂ hm ho.2.1,he,h₁ hm] at hz
  unfold L
  linear_combination hz

include h in
lemma near_turn :
    ∀ᶠ x in 𝓝 tip, 0 < x.1.m → 0 < x.2 → (x.1.actual c).root (Equator.top c x) →
      |x.1.δ| ≤ (c*x.1.m)^N * (x.1.actual c).phaseDefect := by
  have ht : Tendsto (fun x : Family => (x.1,h.r.U x)) (𝓝 tip) (𝓝 tip) := by
    have hh := h.r.U_c.continuous.tendsto tip
    rw [show h.r.U tip = 0 from h.r.U0 origin] at hh
    exact continuousAt_fst.tendsto.prodMk_nhds hh
  filter_upwards [h.hit,ht.eventually (near_radial h.relative)] with x hx hh hm hw hz
  obtain ⟨w,ha,he,hl⟩ := hx hm hw hz.1
  exact hh w ⟨(h.live_pos ha).le,hl.le⟩ ha (he.symm ▸ hz)

end Pair

theorem drift_scaled (N : ℕ) :
    ∀ᶠ c in 𝓝[>] (0:ℝ), ∀ᶠ x in 𝓝 tip, 0 < x.1.m → 0 < x.2 →
      (x.1.actual c).root (Equator.top c x) →
      |x.1.δ| ≤ (c*x.1.m)^N*(x.1.actual c).phaseDefect := by
  obtain ⟨M,_,b,W,he⟩ := sectors (N+1)
  filter_upwards [he] with c hc
  obtain ⟨v,⟨h⟩⟩ := hc.2.exists
  exact h.near_turn

end CrossZero.UpperArc.Corner
namespace CrossZero.UpperArc.Escape
open Horizontal
variable {ι : Type*} {F : Filter ι} {P : ι → Params} {h u : ι → ℝ}
    (s : Escape F P h u 1 0)
include s

theorem corner_drift (N : ℕ) : ∀ᶠ i in F, (P i).root (u i) →
    |(P i).δ| ≤ (h i)^N * (P i).phaseDefect := by
  obtain ⟨c,hc,hc'⟩ := ((Corner.drift_scaled N).and self_mem_nhdsWithin).exists
  have hc'' : 0 < c := hc'
  have ht : Tendsto (fun i => coord c h P i (clock h u i)) F (𝓝 Corner.tip) :=
    (s.chart c).prodMk_nhds s.clock_limit
  filter_upwards [ht.eventually hc,s.pos,s.endpoint] with i hi hp hy
  have hi' := hi (div_pos hp hc'') hy.1
  rw [level_eq P hc'',hy.2,show (coord c h P i (clock h u i)).1.actual c = P i
    from physical_field hc'' hp (P i) 0] at hi'
  simpa only [coord,physical,Settings.m,mul_div_cancel₀ _ hc''.ne'] using hi'

end CrossZero.UpperArc.Escape
namespace CrossZero.UpperArc.Corner

theorem drift : Drift := by
  intro ι U P u s hu
  filter_upwards [s.corner_drift 1,hu,s.small.eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with i hi hv hp
  have hh := hi hv
  rw [pow_one] at hh
  have he : 0 ≤ (P i).phaseDefect := by unfold Params.phaseDefect;positivity
  nlinarith [mul_nonneg (sub_nonneg.mpr hp.le) he]

end CrossZero.UpperArc.Corner
