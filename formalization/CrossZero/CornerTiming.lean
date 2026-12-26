module

public import CrossZero.CornerReady

@[expose] public section

/-! The entrance coordinate labels exactly the true regular turns
in the small interval. Its inverse is differentiated at every
interior point, without smoothness at the endpoint. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Corner
open Horizontal Fiber Saddle
variable {c s t u v a w κ y : ℝ} {p : Settings} {x : Family} {z : Plane}

variable {r : Frame c}

variable {e : End c} {g : Graph c} {d : Factor e r.g}

namespace Frame
variable (r : Frame c)

def Live {e : End c} (d : Factor e r.g) (κ a : ℝ) (x : Family) :=
  x.2 ∈ Ioo (e.edge x.1) κ ∧ κ*d.E x < r.tag d (x.1,a)
def turn {e : End c} (d : Factor e r.g) (κ a : ℝ) (x : Family) :=
  Classical.epsilon fun t => t ∈ Ioo (e.edge x.1) a ∧ r.tag d (x.1,t) = κ*d.E x
def level {e : End c} (d : Factor e r.g) (κ a : ℝ) (x : Family) :=
  Equator.top c (x.1,r.turn d κ a x)
end Frame

namespace Ready
variable (h : Ready r d κ a p)
include h

lemma solve (hw : r.Live d κ a (p,w)) :
    r.turn d κ a (p,w) ∈ Ioo (e.edge p) a ∧
    r.tag d (p,r.turn d κ a (p,w)) = κ*d.E (p,w) := by
  apply Classical.epsilon_spec (p := fun t => t ∈ Ioo (e.edge p) a ∧
    r.tag d (p,t) = κ*d.E (p,w))
  have ht := (r.tag_c d).continuous.comp (f := fun t => (p,t)) (by fun_prop)
  have he := (h.rate w (Ioo_subset_Ioc_self hw.1)).1
  exact intermediate_value_Ioo h.left.le ht.continuousOn
    (show κ*d.E (p,w) ∈ Ioo (r.tag d (p,e.edge p)) (r.tag d (p,a)) from
      ⟨h.at_edge.trans_lt (mul_pos h.scale he),hw.2⟩)

lemma entrance (ht : t ∈ Ioo (e.edge p) a) :
    ∃ w, r.Live d κ a (p,w) ∧ r.turn d κ a (p,w) = t := by
  have h₀ := h.angle (Ioo_subset_Ioc_self ht)
  have hb := h.bounds (Ioo_subset_Ioc_self ht)
  have hc := (continuous_const (y := κ)).mul
    (d.smooth.continuous.comp (f := fun w => (p,w)) (by fun_prop))
  obtain ⟨w,hw,he⟩ := intermediate_value_Ioo h₀.1.le hc.continuousOn
    (show r.tag d (p,t) ∈ Ioo (κ*d.E (p,e.edge p)) (κ*d.E (p,r.U (p,t))) by
      rw [h.zero,mul_zero];exact hb)
  have hl : r.Live d κ a (p,w) :=
    ⟨⟨hw.1,hw.2.trans h₀.2⟩,he.trans_lt
      (h.increasing (Ioo_subset_Icc_self ht) (right_mem_Icc.mpr h.left.le) ht.2)⟩
  exact ⟨w,hl,h.increasing.injOn (Ioo_subset_Icc_self (h.solve hl).1)
    (Ioo_subset_Icc_self ht) ((h.solve hl).2.trans he)⟩

lemma before (hw : r.Live d κ a (p,w)) : w < r.U (p,r.turn d κ a (p,w)) := by
  obtain ⟨ht,he⟩ := h.solve hw
  have hb := (h.bounds (Ioo_subset_Ioc_self ht)).2
  rw [he] at hb
  exact (h.inc.lt_iff_lt (Ioo_subset_Icc_self hw.1) (Ioo_subset_Icc_self
    (h.angle (Ioo_subset_Ioc_self ht)))).mp (lt_of_mul_lt_mul_left hb h.scale.le)

lemma inward (hw : r.Live d κ a (p,w)) (ht : e.edge p < t) (h' : t ≤ w) :
    r.Live d κ a (p,t) :=
  ⟨⟨ht,h'.trans_lt hw.1.2⟩,(mul_le_mul_of_nonneg_left
    (h.inc.monotoneOn ⟨ht.le,h'.trans hw.1.2.le⟩ (Ioo_subset_Icc_self hw.1) h') h.scale.le).trans_lt hw.2⟩

lemma turn_mono : StrictMonoOn (fun w => r.turn d κ a (p,w))
    {w | r.Live d κ a (p,w)} := by
  intro w hw t ht hwt
  obtain ⟨hu,hu'⟩ := h.solve hw
  obtain ⟨hv,hv'⟩ := h.solve ht
  apply (h.increasing.lt_iff_lt (Ioo_subset_Icc_self hu) (Ioo_subset_Icc_self hv)).mp
  rw [hu',hv']
  exact mul_lt_mul_of_pos_left (h.inc (Ioo_subset_Icc_self hw.1) (Ioo_subset_Icc_self ht.1) hwt) h.scale

omit h in
lemma live_near (hw : r.Live d κ a (p,w)) : ∀ᶠ t in 𝓝 w, r.Live d κ a (p,t) := by
  have hc := (continuous_const (y := κ)).mul
    (d.smooth.continuous.comp (f := fun t => (p,t)) (by fun_prop))
  exact (eventually_mem_set.mpr (Ioo_mem_nhds hw.1.1 hw.1.2)).and
    (hc.continuousAt.eventually (gt_mem_nhds hw.2))

lemma derivative (hw : r.Live d κ a (p,w)) :
    ∃ k > 0, HasDerivAt (fun t => r.turn d κ a (p,t)) k w := by
  have hc : ContinuousAt (fun t => r.turn d κ a (p,t)) w := by
    apply continuousAt_of_monotoneOn_of_image_mem_nhds h.turn_mono.monotoneOn (live_near hw)
    have ht := (h.solve hw).1
    exact mem_of_superset (Ioo_mem_nhds ht.1 ht.2) fun _ hu => h.entrance hu
  have hn := h.deriv_pos (Ioo_subset_Ioc_self (h.solve hw).1)
  have ht := lastD_eq (n := 15) (r.tag_c d).contDiffAt (x := (p,r.turn d κ a (p,w)))
  have he := (lastD_eq (n := 15) d.smooth.contDiffAt (x := (p,w))).const_mul κ
  exact ⟨_,div_pos (mul_pos h.scale (h.rate _ (Ioo_subset_Ioc_self hw.1)).2.1) hn,
    HasDerivAt.of_comp_left hc ht he hn.ne' ((live_near hw).mono fun _ ht => (h.solve ht).2)⟩

lemma decreasing (hc : 0 < c) (hm : 0 < p.m) (hw : r.Live d κ a (p,w)) :
    ∃ k < 0, HasDerivAt (fun t => r.level d κ a (p,t)) k w := by
  obtain ⟨k,hk,hd⟩ := h.derivative hw
  have hs : 0 < r.turn d κ a (p,w) := (le_max_left ..).trans_lt (h.solve hw).1.1
  obtain ⟨u,hu,he⟩ := Equator.top_deriv (x := (p,r.turn d κ a (p,w))) hc hm hs
  have h' := he.comp w hd
  exact ⟨_,mul_neg_of_neg_of_pos hu hk,h'⟩

end Ready
end CrossZero.UpperArc.Corner
