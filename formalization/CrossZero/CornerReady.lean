module

public import CrossZero.CornerBox

@[expose] public section

/-! A common inward cut and a strictly increasing positive label
on the open turning line. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Corner
open Horizontal Fiber Saddle
variable {c s t u v a w κ y : ℝ} {p : Settings} {x : Family} {z : Plane}

variable {r : Frame c}

variable {e : End c} {g : Graph c} {d : Factor e r.g}

structure Ready (r : Frame c) {e : End c} (d : Factor e r.g) (κ a : ℝ)
    (p : Settings) : Prop extends Good r d κ p where
  left : e.edge p < a
  fixed : r.U (p,e.edge p) = e.edge p
  rise : StrictMonoOn (fun t => r.U (p,t)) (Icc (e.edge p) a)
  localTurn : ∀ t ∈ Ioc (e.edge p) a, r.U (p,t) < κ ∧ r.V (p,t) ∈ Ioo 0 κ ∧
    0 < lastD r.U (p,t) ∧ 0 < lastD r.V (p,t) ∧ 0 < H c (p,t) ∧
    (0 < p.m → r.read p (r.U (p,t)) (-r.V (p,t)) = upperTurn p.δ (Equator.top c (p,t)))

lemma ready (hc : 0 < c) (r : Frame c) (e : End c) (d : Factor e r.g)
    (hκ : 0 < κ) (h : ∀ᶠ p in 𝓝 origin, Good r d κ p) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ᶠ p in 𝓝 origin, Ready r d κ a p := by
  have ht : ∀ᶠ x in 𝓝 tip, r.U x < κ ∧ r.V x < κ ∧
      0 < lastD r.U x ∧ 0 < lastD r.V x ∧ (e.edge x.1 < x.2 → 0 < H c x ∧
      (0 < x.1.m → r.read x.1 (r.U x) (-r.V x) = upperTurn x.1.δ (Equator.top c x))) := by
    filter_upwards [r.U_c.continuous.continuousAt.eventually
      (gt_mem_nhds (show r.U tip < κ by simpa [tip] using hκ)),
      r.V_c.continuous.continuousAt.eventually
      (gt_mem_nhds (show r.V tip < κ by rwa [r.V0])),r.rates,e.positive r.g,r.read_turn hc]
        with x hu hv hr he hd
    exact ⟨hu,hv,hr.1,hr.2,fun hx => ⟨(he.2.2.2.mp hx).2,
      fun hm => hd hm (he.2.2.2.mp hx).1⟩⟩
  filter_upwards [strip ht,self_mem_nhdsWithin] with a ha h₀
  change 0 < a at h₀
  filter_upwards [ha,h,e.edge_near.eventually (gt_mem_nhds h₀),r.fixed_edge e] with p hp hg hl hf
  have hi : Ioc (e.edge p) a ⊆ Icc (-a) (3*a) :=
    fun _ ht => ⟨(neg_nonpos.mpr h₀.le).trans ((le_max_left ..).trans ht.1.le),
      by linarith [ht.2]⟩
  refine ⟨hg,hl,hf,?_,?_⟩
  · apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (r.U_c.continuous.comp (f := fun t => (p,t)) (by fun_prop)).continuousOn
    rw [interior_Icc]
    exact fun t ht => (hp t (hi (Ioo_subset_Ioc_self ht))).2.2.1
  intro t ht
  obtain ⟨hu,hv,h₁,h₂,hh⟩ := hp t (hi ht)
  exact ⟨hu,⟨r.V_pos (hh ht.1).1,hv⟩,h₁,h₂,hh ht.1⟩

namespace Frame
variable (r : Frame c)
def tag {e : End c} (d : Factor e r.g) (x : Family) := r.V x*d.E (x.1,r.U x)

lemma tag_c {e : End c} (d : Factor e r.g) : ContDiff ℝ 16 (r.tag d) :=
  (r.V_c.of_le (by norm_num)).mul (d.smooth.comp
    (f := fun x : Family => (x.1,r.U x)) (contDiff_fst.prodMk (r.U_c.of_le (by norm_num))))

end Frame

namespace Ready
variable (h : Ready r d κ a p)
include h

lemma angle (ht : t ∈ Ioc (e.edge p) a) : r.U (p,t) ∈ Ioo (e.edge p) κ := by
  refine ⟨?_,(h.localTurn _ ht).1⟩
  exact h.fixed.symm.trans_lt
    (h.rise (left_mem_Icc.mpr h.left.le) (Ioc_subset_Icc_self ht) ht.1)

lemma at_edge : r.tag d (p,e.edge p) = 0 := by
  rw [Frame.tag,h.fixed,h.zero,mul_zero]

lemma bounds (ht : t ∈ Ioc (e.edge p) a) :
    r.tag d (p,t) ∈ Ioo 0 (κ*d.E (p,r.U (p,t))) := by
  have hv := (h.localTurn t ht).2.1
  have he := (h.rate _ (Ioo_subset_Ioc_self (h.angle ht))).1
  exact ⟨mul_pos hv.1 he,mul_lt_mul_of_pos_right hv.2 he⟩

lemma deriv_pos (ht : t ∈ Ioc (e.edge p) a) : 0 < lastD (r.tag d) (p,t) := by
  obtain ⟨_,hv,hu,hv',_⟩ := h.localTurn _ ht
  obtain ⟨hp,hd,_⟩ := h.rate _ (Ioo_subset_Ioc_self (h.angle ht))
  have hh := (lastD_eq (x := (p,t)) (n := 16) r.V_c.contDiffAt).mul
    ((lastD_eq (x := (p,r.U (p,t))) (n := 15) d.smooth.contDiffAt).comp t
      (lastD_eq (x := (p,t)) (n := 16) r.U_c.contDiffAt))
  exact hh.deriv.trans_gt (add_pos (mul_pos hv' hp) (mul_pos hv.1 (mul_pos hd hu)))

lemma increasing : StrictMonoOn (fun t => r.tag d (p,t)) (Icc (e.edge p) a) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    ((r.tag_c d).continuous.comp (f := fun t => (p,t)) (by fun_prop)).continuousOn
  rw [interior_Icc]
  exact fun t ht => h.deriv_pos (Ioo_subset_Ioc_self ht)

end Ready
end CrossZero.UpperArc.Corner
