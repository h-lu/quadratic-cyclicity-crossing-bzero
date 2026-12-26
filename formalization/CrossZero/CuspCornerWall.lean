module

public import CrossZero.CuspCornerGain

@[expose] public section

/-! A uniform neighbourhood suffices for the logarithmic obstruction.
The positive lower bound itself is allowed to depend on the fixed field. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Cusp
open Horizontal UpperArc UpperArc.Corner
variable {K : Set BasePoint} {N : ℕ} {b : Chart K (8+1)} {W : Weight b (N+1)}
  {p : Settings} {c a k v r θ t y l : ℝ} {z : Zoom} {x : Foot}
  {ι : Type*} {F : Filter ι} {Z : ι → Zoom} {T : ι → ℝ}
  {h : Pair W c v}
variable {U : Ultrafilter Record} {V : Record → Ultrafilter Record}
  {w : Record} {I : Filter Record} {A : Record → Zoom} {M : ℝ}
open Peak (atTime)

def CornerWall (h : Pair W c v) (z : Zoom) :=
  ∃ ε > (0:ℝ), ∀ᶠ t in 𝓝[>] z.2.2, h.valid (atTime z t) →
    ∃ q, HasDerivAt (cornerD h z) q t ∧ ε ≤ (t-z.2.2)*q

lemma corner_wall (h : Pair W c v) (hd : p.δ = 0) (hk : p.k = 0) (ha : p.a = 1) :
    ∀ᶠ z in 𝓝 ((0:ℝ),p,(0:ℝ)), CornerSides h z → z.2.2 = h.edgeTime z → CornerWall h z := by
  obtain ⟨hc,hp,hw,hs⟩ := corner_gain h hd hk ha
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hp),hw.eventually (by simp),
    hs.eventually (by simp),(Pair.zoom_t hd hk ha).fst_nhds.eventually h.d.edge,
    eventually_eventually_nhds.mpr (corner_slope h hd hk ha)]
    with z hv hw' hs' he hh h₀ hz
  obtain ⟨hl,hr⟩ := h₀.stopped hz
  rw [h₀.edge hz] at he
  have hη : h.η z = 0 := he
  have hq : 0 < cornerSurplus h z := by
    rw [cornerSurplus,h.separate,hη,zero_mul,add_zero,Pair.rrate,show h.d.E (zoom z) = 0 from he,
      zero_mul,zero_mul,_root_.sub_zero]
    exact mul_pos hv hr
  have hn : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε*cornerPrice h z < cornerSurplus h z :=
    ((continuous_id.mul continuous_const).continuousAt.eventually (gt_mem_nhds
      (show 0*cornerPrice h z < cornerSurplus h z by rwa [zero_mul]))).filter_mono
        nhdsWithin_le_nhds
  obtain ⟨ε,hε,he'⟩ := (eventually_mem_nhdsWithin.and hn).exists
  have ht := (hw'.continuousAt.const_mul ε).eventually_lt hs'.continuousAt he'
  refine ⟨ε,hε,?_⟩
  filter_upwards [(time_t z).eventually hh,(time_t z).eventually ht] with t hi hu ht'
  have hj := corner_lower ht' (hi ht') hl hu.le
  change ∃ q, HasDerivAt (cornerD h z) q t ∧ ε ≤ (t-h.edgeTime z)*q at hj
  rwa [← hz] at hj

end CrossZero.Cusp
