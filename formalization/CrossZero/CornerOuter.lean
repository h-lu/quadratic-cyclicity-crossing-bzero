module

public import CrossZero.CornerFace

@[expose] public section

/-! Unbounded lower scale. The right endpoint value tends to one,
so the derivative comparison is strictly monotone. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Corner
open Horizontal Fiber Saddle
variable {c s t u v a w κ y : ℝ} {p : Settings} {x : Family} {z : Zoom}

variable {K : Set BasePoint} {N : ℕ} {b : Chart K (8+1)}
  {W : Weight b (N+1)} {M : ℝ}
open Peak (atTime)

namespace Pair
variable (h : Pair W c v)

def outerF (z : Zoom) := -h.G z + h.η z*(h.H₁ z/h.ρ z)

lemma derivative_unit {F : ℝ → ℝ} (hv : h.valid z)
    (hq : ContDiffAt ℝ 2 (h.level z) z.2.2) (hf : DifferentiableAt ℝ F z.2.2)
    (hh : Tracks ((UpperArc.field c z).D 1) (h.level z) F z.2.2) :
    UnitSlope ((UpperArc.field c z).D 1) (h.level z) F z.2.2 :=
  hh.unit (deriv_diff ((hv.2.D_smooth 1).here.of_le (by simp))) (hq.differentiableAt (by norm_num)) hf

lemma outer_c (hd : p.δ = 0) (hk : p.k = 0) (ha : p.a = 1)
    (hm : p.m = 0) (hg : p.g = 1) :
    ContDiffAt ℝ 7 h.outerF (0,p,0) ∧ lastD (fun x : Base × ℝ =>
      h.outerF (x.1.1,x.1.2,x.2)) ((0,p),0) = -1 := by
  have hρ : h.ρ (0,p,0) = 1 := by rw [h.ρ_face hd hk ha,hm,hg];norm_num
  have hx := (h.H₁_c hd hk ha).div ((h.ρ_c hd hk ha).of_le (by norm_num))
    (show h.ρ (0,p,0) ≠ 0 by rw [hρ];norm_num)
  have hf : ContDiffAt ℝ 7 (fun t => h.H₁ (0,p,t)/h.ρ (0,p,t)) 0 :=
    hx.comp _ (f := fun t => ((0:ℝ),p,t)) (by fun_prop)
  refine ⟨((h.G_c hd hk ha).of_le (by norm_num)).neg.add
    ((h.η_c.of_le (by norm_num)).contDiffAt.mul hx),?_⟩
  have hh := (h.G_d hd hk ha).neg.add
    ((h.η_d hd hk ha).mul (hf.differentiableAt (by norm_num)).hasDerivAt)
  exact hh.deriv.trans (by simp [h.η0 hd hk ha])

def outerRow (z : Zoom) :=
  UnitSlope ((UpperArc.field c z).D 1) (h.level z) (fun t => h.outerF (atTime z t)) z.2.2 ∧
    deriv (fun t => h.outerF (atTime z t)) z.2.2 < 0

lemma outer (hd : p.δ = 0) (hk : p.k = 0) (ha : p.a = 1)
    (hm : p.m = 0) (hg : p.g = 1) :
    ∀ᶠ z in 𝓝 ((0:ℝ),p,(0:ℝ)), h.valid z → h.outerRow z := by
  obtain ⟨hf,he⟩ := h.outer_c hd hk ha hm hg
  have hρ : h.ρ (0,p,0) = 1 := by rw [h.ρ_face hd hk ha,hm,hg];norm_num
  let f (x : Base × ℝ) := h.outerF (x.1.1,x.1.2,x.2)
  have hc : ContDiffAt ℝ 7 f (((0:ℝ),p),0) :=
    hf.comp (((0:ℝ),p),(0:ℝ)) (f := fun x : Base × ℝ => (x.1.1,x.1.2,x.2))
      (contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.prodMk contDiffAt_snd))
  have ht : ContinuousAt (fun z : Zoom => ((z.1,z.2.1),z.2.2)) ((0:ℝ),p,(0:ℝ)) := by fun_prop
  have hi := (lastD_smooth (n := 6) hc).continuousAt.eventually
    (gt_mem_nhds (he.trans_lt (neg_neg_of_pos one_pos)))
  filter_upwards [h.track hd hk ha,(zoom_t hd hk ha).eventually h.level_c,
    (h.ρ_c hd hk ha).continuousAt.eventually (lt_mem_nhds (hρ.trans_gt one_pos)),ht.eventually hi]
    with z hh hq hr hf hv
  change deriv (fun t => h.outerF (atTime z t)) z.2.2 < 0 at hf
  refine ⟨h.derivative_unit hv (hq hv.1.2) (differentiableAt_of_deriv_ne_zero hf.ne)
    ((hh hv).transfer (G := fun _ => h.ρ z) (differentiableAt_const _) hr ?_),hf⟩
  apply Eventually.of_forall
  intro t
  rw [h.decompose,outerF,show h.ρ (atTime z t) = h.ρ z from rfl]
  field_simp

end Pair
end CrossZero.UpperArc.Corner
