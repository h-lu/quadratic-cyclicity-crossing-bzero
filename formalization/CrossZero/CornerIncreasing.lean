module

public import CrossZero.CornerSector

@[expose] public section

/-! The labels measured from the moving boundary are strictly
positive on the entire physical part of the centre axis. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Corner
open Horizontal Fiber Saddle
variable {c s t u v a w κ y : ℝ} {p : Settings} {x : Family} {z : Plane}

variable {K : Set BasePoint} {N : ℕ} {b : Chart K (8+1)}
  {W : Weight b (N+1)} {M : ℝ}

lemma rises {F : Family → ℝ} (hc : ContDiffAt ℝ 10 F tip) (hp : 0 < lastD F tip) :
    ∀ᶠ x in 𝓝 tip, StrictMonoOn (fun u => F (x.1,u)) (Icc 0 x.2) := by
  have hi := near_radial ((hc.eventually (by simp)).and
    ((lastD_smooth (n := 9) hc).continuousAt.eventually (lt_mem_nhds hp)))
  filter_upwards [hi] with x hx
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · exact fun t ht => (lastD_eq (n := 9) (hx t ht).1).continuousAt.continuousWithinAt
  exact fun t ht => (hx t (interior_subset ht)).2

namespace Pair
variable (h : Pair W c v)

lemma L_der : lastD h.L tip = h.f.U tip := by
  have hh := ((hasDerivAt_id' (0:ℝ)).mul
    (lastD_eq (n := 9) (x := tip) h.f.smooth)).deriv
  exact hh.trans (by simp [tip])

lemma margins : ∀ᶠ x in 𝓝 tip, h.live x →
    h.L (x.1,h.e.edge x.1) < h.L x ∧ h.g.R (x.1,0) < h.R x := by
  filter_upwards [rises h.L_c (h.L_der.trans_gt h.f.positive),
    h.launch_t.eventually (rises h.g.smooth h.g.positive),h.d.positive] with x hl hr he hx
  have hp := (h.live_pos hx).le
  have hd := he hx.2
  exact ⟨hl ⟨le_max_left ..,hx.2.le⟩ (right_mem_Icc.mpr hp) hx.2,
    hr (left_mem_Icc.mpr hd.le) (right_mem_Icc.mpr hd.le) hd⟩

lemma high (A : ℝ) : ∀ᶠ x in 𝓝 tip, h.live x → A < h.Q x := by
  have ha := h.ready.self_of_nhds.left
  rw [h.e.edge0] at ha
  have hs : ContinuousAt (fun x : Family => A*(c*x.1.m)^2) tip := by unfold Settings.m;fun_prop
  have hh : A*(c*tip.1.m)^2 < 1/h.a := by simpa [tip,origin] using one_div_pos.mpr ha
  filter_upwards [hs.eventually (gt_mem_nhds hh),h.feasible,continuousAt_fst.eventually h.ready]
    with x hx hf hr hm
  obtain ⟨ht,he⟩ := hr.solve (hf hm.2)
  have hp : 0 < h.r.turn h.d h.κ h.a x := (le_max_left ..).trans_lt ht.1
  exact (lt_div_iff₀ (pow_pos (mul_pos h.scale hm.1) 2)).mpr (lt_trans hx
    (one_div_lt_one_div_of_lt hp ht.2))

lemma opens (A : ℝ) : ∀ᶠ x in 𝓝 tip, h.live x → A < h.Q x ∧
    ((x.1.actual c).passes (h.Q x) ↔ (x.1.actual c).openTurn (h.Q x)) := by
  filter_upwards [h.high A,h.gates] with x hx hg hm
  exact ⟨hx hm,(hg hm).1.open_iff (hg hm).2.1⟩

end Pair
end CrossZero.UpperArc.Corner
