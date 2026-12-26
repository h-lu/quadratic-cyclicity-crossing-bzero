module

public import CrossZero.CuspCornerWidth

@[expose] public section

/-! The inverse turn is jointly smooth on the true interior. The
implicit solution stays on the same branch by strict monotonicity. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Cusp
open Horizontal UpperArc UpperArc.Corner
variable {K : Set BasePoint} {N : ℕ} {b : Chart K (8+1)} {W : Weight b (N+1)}
  {p : Settings} {c a k v r θ t y l : ℝ} {z : Zoom} {x : Foot}
  {ι : Type*} {F : Filter ι} {Z : ι → Zoom} {T : ι → ℝ}
  {h : Pair W c v}

lemma turn_diff (h : Pair W c v) :
    ∀ᶠ x in 𝓝 tip, h.live x →
      ContDiffAt ℝ 1 (h.r.turn h.d h.κ h.a) x := by
  filter_upwards [continuousAt_fst.eventually (eventually_eventually_nhds.mpr h.ready),
    continuousAt_fst.eventually (h.e.smooth.eventually (by simp)),
    eventually_eventually_nhds.mpr h.feasible,h.live_near] with x hr hj hf hl hx
  let T := h.r.turn h.d h.κ h.a
  let G (z : Foot × ℝ) := h.r.tag h.d (z.1.1,z.2)-h.κ*h.d.E z.1
  have hw := hf.self_of_nhds hx.2
  have hs := hr.self_of_nhds.solve hw
  have hc : ContDiffAt ℝ 1 G (x,T x) := by
    have ha := (h.r.tag_c h.d).of_le (by norm_num : (1:ℕ∞ω) ≤ 16)
    have hb := h.d.smooth.of_le (by norm_num : (1:ℕ∞ω) ≤ 16)
    unfold G
    fun_prop
  have hg : G (x,T x) = 0 := sub_eq_zero.mpr hs.2
  have hd := (Saddle.lastD_eq (n := 15) (h.r.tag_c h.d).contDiffAt
    (x := (x.1,T x))).sub_const (h.κ*h.d.E x)
  obtain ⟨f,he,hf',hp,_⟩ := Saddle.implicit_finite (n := 1) le_rfl hc hg hd
    (hr.self_of_nhds.deriv_pos (Ioo_subset_Ioc_self hs.1)).ne'
  have hu : h.e.edge x.1 < f x := he.trans_gt hs.1.1
  have hv : f x < h.a := he.trans_lt hs.1.2
  have ht : ContinuousAt (fun u : Foot => h.e.edge u.1) x :=
    continuousAt_const.max (hj.continuousAt.comp (f := Prod.fst) continuousAt_fst)
  apply hf'.congr_of_eventuallyEq
  filter_upwards [hl hx,hf,continuousAt_fst.eventually hr,hp,
    ht.eventually_lt hf'.continuousAt hu,hf'.continuousAt.eventually (gt_mem_nhds hv)]
    with y hy h₁ h₂ h₃ h₄ h₅
  have hi := h₂.solve (h₁ hy.2)
  exact h₂.increasing.injOn (Ioo_subset_Icc_self hi.1) ⟨h₄.le,h₅.le⟩
    (hi.2.trans (sub_eq_zero.mp h₃).symm)

lemma corner_height (h : Pair W c v) :
    ∀ᶠ x in 𝓝 tip, h.live x → ContDiffAt ℝ 1 h.Q x := by
  filter_upwards [turn_diff h,h.feasible,continuousAt_fst.eventually h.ready]
    with x ht hf hr hx
  have hp := (le_max_left ..).trans_lt (hr.solve (hf hx.2)).1.1
  have hn : ContDiffAt ℝ 1 (fun x : Foot => (c*x.1.m)^2) x := by unfold Settings.m;fun_prop
  exact (contDiffAt_const.div (ht hx) hp.ne').div hn (sq_pos_of_pos (mul_pos h.scale hx.1)).ne'

lemma corner_compare (h : Pair W c v) :
    ∀ᶠ x in 𝓝 tip, h.live x → (x.1.actual c).openTurn (h.Q x) →
      ∀ d, CompareAt c d h.Q (closing W c v h.L (cornerR h))
        (balance W c v d h.L (cornerR h) (cornerU h)) x := by
  filter_upwards [corner_height h,h.nearby,h.live_near,eventually_eventually_nhds.mpr
    (cornerU_eq h)] with x ht hm hn he hx ho d
  have hp := ((actual_c (r := 1) c).continuous.continuousAt.comp
    (x := x) (f := Prod.fst) continuousAt_fst).prodMk (ht hx).continuousAt
  have hu := hp.eventually ho.eventually_joint
  refine ⟨(ht hx).differentiableAt one_ne_zero,?_,?_⟩
  · filter_upwards [hm hx,hu] with y hy hv
    rw [closing,cornerR_swap]; exact hy.gates.value hv.passes
  filter_upwards [eventually_eventually_nhds.mpr (hm hx),hu,hn hx,he] with y hy hv hl hj
  have hs : Tendsto (fun t : ℝ => (y.1,t)) (𝓝 y.2) (𝓝 y) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have ha := Moving.test (q := fun t => h.Q (y.1,t))
    (m := fun t => h.m (y.1,t)) (y := fun t => h.L (y.1,t)) (z := fun t => h.R (y.1,t))
    (u := fun t => h.lrate (y.1,t)) (j := fun t => h.rrate (y.1,t)) (hs.eventually hy) hv d
  rw [balance,hj hl.2,lowerJ,cornerR_swap]
  exact ha

end CrossZero.Cusp
