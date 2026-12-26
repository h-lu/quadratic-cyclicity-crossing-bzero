module

public import CrossZero.CornerLabels

@[expose] public section

/-! Fixed sections in a uniform central box. The horizontal rate
and the derivative of the integrating factor are positive exactly
where the orbit segments will be used. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Corner
open Horizontal Fiber Saddle
variable {c s t u v a w κ y : ℝ} {p : Settings} {x : Family} {z : Plane}

variable {r : Frame c}

variable {e : End c} {g : Graph c} {d : Factor e r.g}

structure Good (r : Frame c) {e : End c} (d : Factor e r.g) (κ : ℝ) (p : Settings) : Prop where
  scale : 0 < κ
  low : e.edge p < κ
  zero : d.E (p,e.edge p) = 0
  safe : ∀ t ∈ Icc 0 κ, ∀ v ∈ Icc (-κ) κ, r.Safe (p,t,v)
  rate : ∀ t ∈ Ioc (e.edge p) κ,
    0 < d.E (p,t) ∧ 0 < lastD d.E (p,t) ∧ 0 < r.g.curve (p,t) ∧
      t*r.g.curve (p,t)*lastD d.E (p,t) = r.g.decay (p,t)*d.E (p,t)

lemma good (r : Frame c) (e : End c) (d : Factor e r.g) :
    ∀ᶠ κ in 𝓝[>] (0:ℝ), ∀ᶠ p in 𝓝 origin, Good r d κ p := by
  have hr : ∀ᶠ x in 𝓝 tip, e.edge x.1 < x.2 →
      0 < d.E x ∧ 0 < lastD d.E x ∧ 0 < r.g.curve x ∧
        x.2*r.g.curve x*lastD d.E x = r.g.decay x*d.E x := by
    filter_upwards [d.slope,d.law,e.positive r.g,continuousAt_fst.eventually (e.speed r.g)]
      with x he hh hp hs hx
    obtain ⟨hl,hd⟩ := he hx
    refine ⟨hl,hd,mul_pos (hp.2.2.2.mp hx).2 (r.g.pos _),?_⟩
    have hn := hp.2.1
    rw [show e.M r.g x = x.2*r.g.curve x/r.g.decay x from hs x.2] at hh
    field_simp at hh
    linear_combination hh
  filter_upwards [self_mem_nhdsWithin,small_box r.safe,strip hr] with κ hκ hu ht
  change 0 < κ at hκ
  filter_upwards [e.edge_near.eventually (gt_mem_nhds hκ),d.edge,hu,ht] with p hp hd hh hs
  refine ⟨hκ,hp,hd,fun t hi => hh _ ⟨(neg_nonpos.mpr hκ.le).trans hi.1,hi.2⟩,fun t hi =>
    hs _ ⟨?_,by linarith [hi.2]⟩ hi.1⟩
  exact (neg_nonpos.mpr hκ.le).trans ((le_max_left ..).trans hi.1.le)

namespace Good
variable (h : Good r d κ p)
include h

lemma inc : StrictMonoOn (fun t => d.E (p,t)) (Icc (e.edge p) κ) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (d.smooth.continuous.comp (f := fun t => (p,t)) (by fun_prop)).continuousOn
  rw [interior_Icc]
  exact fun t ht => (h.rate t (Ioo_subset_Ioc_self ht)).2.1

lemma pass (hc : 0 < c) (hm : 0 < p.m) (hw : e.edge p < w)
    (hu : u ≤ κ) (hh : w < u) (hv : v ∈ Ioc 0 κ)
    (he : v*d.E (p,w) = y*d.E (p,u)) :
    Above ((-1:ℝ) • (p.actual c).field) (r.read p w (-v)) (r.read p u (-y)) := by
  have hw' : w ∈ Ioc (e.edge p) κ := ⟨hw,hh.le.trans hu⟩
  have hp := (h.rate _ hw').1
  have hq := (h.rate u ⟨hw.trans hh,hu⟩).1
  let V (t : ℝ) := -(v*d.E (p,w))/d.E (p,t)
  have h₁ : V w = -v := by unfold V;rw [neg_div,mul_div_cancel_right₀ _ hp.ne']
  have h₂ : V u = -y := by unfold V;rw [he,neg_div,mul_div_cancel_right₀ _ hq.ne']
  rw [← h₁,← h₂]
  refine r.flight hc hm hh ?_
  intro t ht
  have hi : t ∈ Ioc (e.edge p) κ := ⟨hw.trans_le ht.1,ht.2.trans hu⟩
  obtain ⟨hd,_,hg,hg'⟩ := h.rate t hi
  have ht' : 0 < t := (le_max_left ..).trans_lt hi.1
  have hv' : V t ∈ Icc (-κ) κ := by
    unfold V;rw [neg_div]
    have hle := h.inc.monotoneOn (Ioc_subset_Icc_self hw') (Ioc_subset_Icc_self hi) ht.1
    have h₃ : v*d.E (p,w)/d.E (p,t) ≤ v :=
      (div_le_iff₀ hd).mpr (mul_le_mul_of_nonneg_left hle hv.1.le)
    exact ⟨neg_le_neg (h₃.trans hv.2),(neg_nonpos.mpr
      (div_nonneg (mul_pos hv.1 hp).le hd.le)).trans h.scale.le⟩
  refine ⟨h.safe _ ⟨ht'.le,hi.2⟩ _ hv',ht',hg,?_⟩
  have hδ := lastD_eq (n := 15) d.smooth.contDiffAt (x := (p,t))
  refine ((hasDerivAt_const t (-(v*d.E (p,w)))).div hδ hd.ne').congr_deriv ?_
  unfold V
  dsimp only
  field_simp
  linear_combination v*d.E (p,w)*hg'

end Good
end CrossZero.UpperArc.Corner
