module

public import CrossZero.PathRectangle

@[expose] public section

/-! The bounds survive the choice of any sufficiently small fixed
cut, then any sufficiently small fixed parameter width. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Transition
open Horizontal UpperArc
variable {a c h r v t y u g δ s β ε γ ξ θ Q : ℝ} {p : Settings}
open Saddle
variable {x : Full} {z : Arg}
namespace Setup
variable {P : Setup} {A η e : ℝ}

structure Slab (P : Setup) (Q A η s e r : ℝ) : Prop extends P.Box Q A η where
  distance : s ∈ Ioc 0 η
  width : e ∈ Ioc 0 η
  scale : r ∈ Ioc 0 η
  drift : r^2 ≤ η
  center : P.TR ((r,0),0) < A*r^2
  left : P.TR ((r,0),-e) < 1/16*P.TR ((r,0),0)
  right : P.TR ((r,0),0) < 1/16*P.TR ((r,0),e)
  edge : ∀ g, |g| ≤ e → P.TR ((r,0),0) < 1/16*P.TR ((r,s),g)

lemma flat_center (P : Setup) (ha : 0 < A) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), P.TR ((r,0),0) < A*r^2 := by
  obtain ⟨R,hR,he⟩ := P.TR_factor
  have hc : ContinuousAt (fun r : ℝ => r^2*R ((r,0),0)) 0 := by
    have h : ContinuousAt (fun r : ℝ => R ((r,0),0)) 0 :=
      hR.continuousAt.comp (f := fun r => ((r,0),0)) (by fun_prop)
    exact (continuousAt_id.pow 2).mul h
  filter_upwards [hc.continuousWithinAt.eventually (gt_mem_nhds
    (show (0:ℝ)^2*R ((0,0),0) < A by simpa using ha)),self_mem_nhdsWithin] with r hr h
  change r^2*R ((r,0),0) < A at hr
  rw [he]
  change r^4*R ((r,0),0) < A*r^2
  linarith [mul_lt_mul_of_pos_right hr (sq_pos_of_pos (show 0 < r from h))]

lemma Box.slabs (b : P.Box Q A η) : ∀ᶠ s in 𝓝[>] (0:ℝ),
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ), P.Slab Q A η s e r := by
  have ho : (0:ℝ) ∈ Icc 0 η := ⟨le_rfl,b.size.le⟩
  have h₀ : |(0:ℝ)| ≤ η := by simpa using b.size.le
  filter_upwards [P.edge_drop,Ioo_mem_nhdsGT b.size] with s h hs
  obtain ⟨a,ha,he,hc⟩ := b.uniform_edge (Ioo_subset_Icc_self hs) h
  filter_upwards [P.shift_drop,Ioo_mem_nhdsGT ha] with e hd hε
  have hp := hε.2.le.trans he
  have hn : |-e| ≤ η := by rwa [abs_neg,abs_of_pos hε.1]
  have hj : |e| ≤ η := by rwa [abs_of_pos hε.1]
  have ht : ContinuousAt (fun r : ℝ => r^2) 0 := by fun_prop
  filter_upwards [b.compare_at ho hn ho h₀ hd.2,b.compare_at ho h₀ ho hj hd.1,
    Ioo_mem_nhdsGT ha,P.flat_center b.a,ht.continuousWithinAt.eventually
      (gt_mem_nhds (by simpa using b.size : (0:ℝ)^2 < η))]
    with r hl hr h' h₁ h₂
  exact ⟨b,Ioo_subset_Ioc_self hs,⟨hε.1,hp⟩,⟨h'.1,h'.2.le.trans he⟩,
    h₂.le,h₁,hl,hr,fun g hg => hc r (Ioo_subset_Ioc_self h') g (hg.trans hε.2.le)⟩

namespace Slab
variable (b : P.Slab Q A η s e r)
include b

lemma o : (0:ℝ) ∈ Icc 0 s := left_mem_Icc.mpr b.distance.1.le
lemma g0 : |(0:ℝ)| ≤ e := by simpa using b.width.1.le
lemma d0 : (0:ℝ) ∈ Icc 0 (r^2) := left_mem_Icc.mpr (sq_pos_of_pos b.scale.1).le

lemma at_point (ht : t ∈ Icc 0 s) (hg : |g| ≤ e) (hd : δ ∈ Icc 0 (r^2)) :
    P.Good A Q (atPath r t g δ) :=
  b.good _ _ _ _ (Ioc_subset_Icc_self b.scale) ⟨ht.1,ht.2.trans b.distance.2⟩
    (hg.trans b.width.2) ⟨hd.1,hd.2.trans b.drift⟩

lemma mono (hg : |g| ≤ e) : StrictMonoOn (fun t => P.TR ((r,t),g)) (Icc 0 s) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun t ht =>
    ((b.at_point ht hg b.d0).TR_c.comp (f := fun t => ((r,t),g))
      (by fun_prop)).continuousWithinAt) ?_
  intro t ht
  have h := interior_subset ht
  rw [interior_Icc] at ht
  exact P.R_deriv (z := ((r,t),g)) (((b.at_point h hg b.d0).passage b.scale.1 ht.1).2)

end Slab
end Setup
end CrossZero.Transition
