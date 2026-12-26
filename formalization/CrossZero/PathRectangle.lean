module

public import CrossZero.PathBox

@[expose] public section

/-! Uniform separation of three boundary values in a fixed rectangle. -/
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

lemma compare {v u : ℝ} (h : 0 < r)
    (hx : P.LogLaw ((r,t),g)) (hy : P.LogLaw ((r,u),v))
    (hh : 0 < P.AR ((r,t),g)-P.AR ((r,u),v)+(P.c*r)^2*Real.log (1/16)) :
    P.TR ((r,t),g) < 1/16*P.TR ((r,u),v) := by
  apply ratio_bound hx.tr hy.tr (sq_pos_of_pos (mul_pos P.pos h)) (by norm_num) _ hh
  change -P.d ((r,t),g)*Real.log _ - -P.d ((r,u),v)*Real.log _ = _
  rw [hx.right,hy.right];ring

lemma shift_rect {φ : Arg → ℝ} (c : ℝ)
    (h₁ : ContinuousAt φ ((0,0),0)) (h₂ : ContinuousAt φ ((0,s),0))
    (h : φ ((0,s),0) < φ ((0,0),0)) :
    ∃ u > 0, ∀ r g : ℝ, |r| ≤ u → |g| ≤ u →
      0 < φ ((r,0),0)-φ ((r,s),g)+(c*r)^2*Real.log (1/16) := by
  have hc : ContinuousAt (fun x : Full => φ ((x.1.1.1,0),0)-φ ((x.1.1.1,s),x.1.2)+
      (c*x.1.1.1)^2*Real.log (1/16)) 0 :=
    ((h₁.comp (f := fun x : Full => ((x.1.1.1,0),0))
      (by fun_prop)).sub (h₂.comp (f := fun x : Full => ((x.1.1.1,s),x.1.2))
      (by fun_prop))).add (show ContinuousAt (fun x : Full => (c*x.1.1.1)^2*Real.log (1/16)) 0 by fun_prop)
  have hh : 0 < φ ((0,0),0)-φ ((0,s),0)+(c*0)^2*Real.log (1/16) := by
    rw [mul_zero,zero_pow (by decide : 2 ≠ 0),zero_mul,add_zero,sub_pos]
    exact h
  have H : ∀ᶠ x in 𝓝 (0:Full), 0 < φ ((x.1.1.1,0),0)-φ ((x.1.1.1,s),x.1.2)+
      (c*x.1.1.1)^2*Real.log (1/16) := hc.eventually (lt_mem_nhds hh)
  obtain ⟨u,hu,he⟩ := small_rect H
  exact ⟨u,hu,fun r g hr hg => he r 0 g 0 hr (by simpa using hu.le) hg (by simpa using hu.le)⟩

namespace Box
variable (b : P.Box Q A η)
include b

lemma val (hr : r ∈ Icc (0:ℝ) η) (ht : t ∈ Icc (0:ℝ) η) (hg : |g| ≤ η) :
    P.Good A Q (atPath r t g 0) := b.good _ _ _ _ hr ht hg ⟨le_rfl,b.size.le⟩

lemma ar (ht : t ∈ Icc (0:ℝ) η) (hg : |g| ≤ η) :
    ContinuousAt P.AR ((0,t),g) := (b.val ⟨le_rfl,b.size.le⟩ ht hg).AR_c

lemma compare_at {v u : ℝ} (ht : t ∈ Icc (0:ℝ) η) (hg : |g| ≤ η)
    (hu : u ∈ Icc (0:ℝ) η) (hv : |v| ≤ η) (hh : P.AR ((0,u),v) < P.AR ((0,t),g)) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), P.TR ((r,t),g) < 1/16*P.TR ((r,u),v) := by
  have hc : ContinuousAt (fun r : ℝ => P.AR ((r,t),g)-P.AR ((r,u),v)+
      (P.c*r)^2*Real.log (1/16)) 0 :=
    (((b.ar ht hg).comp (f := fun r : ℝ => ((r,t),g)) (by fun_prop)).sub
      ((b.ar hu hv).comp (f := fun r : ℝ => ((r,u),v)) (by fun_prop))).add (by fun_prop)
  have hh' : 0 < P.AR ((0,t),g)-P.AR ((0,u),v)+(P.c*0)^2*Real.log (1/16) := by simpa using hh
  filter_upwards [hc.continuousWithinAt.eventually (lt_mem_nhds hh'),
    Ioo_mem_nhdsGT b.size] with r hr h
  exact compare h.1 ((b.val (Ioo_subset_Icc_self h) ht hg).logLaw h.1)
    ((b.val (Ioo_subset_Icc_self h) hu hv).logLaw h.1) hr

lemma uniform_edge (hs : s ∈ Icc (0:ℝ) η) (h : P.AR ((0,s),0) < P.AR 0) :
    ∃ a > 0, a ≤ η ∧ ∀ r ∈ Ioc (0:ℝ) a, ∀ g, |g| ≤ a →
      P.TR ((r,0),0) < 1/16*P.TR ((r,s),g) := by
  have h₀ : |(0:ℝ)| ≤ η := by simpa using b.size.le
  obtain ⟨u,hu,he⟩ := shift_rect P.c P.AR_smooth.continuousAt (b.ar hs h₀) h
  refine ⟨min u η,lt_min hu b.size,min_le_right _ _,?_⟩
  intro r hr g hg
  have hh := (le_min_iff.mp hr.2)
  have hv := le_min_iff.mp hg
  have hm : r ∈ Icc (0:ℝ) η := ⟨hr.1.le,hh.2⟩
  exact compare hr.1 ((b.val hm ⟨le_rfl,b.size.le⟩ h₀).logLaw hr.1)
    ((b.val hm hs hv.2).logLaw hr.1)
    (he r g (by rw [abs_of_pos hr.1];exact hh.1) hv.1)

end Box
end Setup
end CrossZero.Transition
