module

public import CrossZero.PathSlab

@[expose] public section

/-! Match the separatrix heights at g=0. The derivative divided
by the dominant power is positive up to t=0. -/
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

def value (P : Setup) (r δ g t : ℝ) := P.F (atPath r t g δ)

lemma rising_segment {f w : ℝ → ℝ} (hs : 0 < s) (hw : 0 < w 0)
    (hc : ContinuousAt w 0) (hf : ContinuousOn f (Icc 0 s))
    (hd : ∀ t ∈ Ioo (0:ℝ) s, 0 < w t → 0 < deriv f t) :
    ∃ u ∈ Ioo (0:ℝ) s, StrictMonoOn f (Icc 0 u) := by
  have hh : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < w t := hc.continuousWithinAt.eventually (lt_mem_nhds hw)
  obtain ⟨a,ha,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hh
  obtain ⟨u,hu,h⟩ := exists_between (lt_min hs (show 0 < a from ha))
  obtain ⟨hs',ha'⟩ := lt_min_iff.mp h
  refine ⟨u,⟨hu,hs'⟩,strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (hf.mono (Icc_subset_Icc_right hs'.le)) ?_⟩
  intro t ht
  rw [interior_Icc] at ht
  exact hd t ⟨ht.1,ht.2.trans hs'⟩ (he ⟨ht.1,ht.2.trans ha'⟩)

namespace Slab
variable (b : P.Slab Q A η s e r)
include b

lemma cont (ht : t ∈ Icc 0 s) (hg : |g| ≤ e) (hd : δ ∈ Icc 0 (r^2)) :
    ContinuousAt (P.value r δ g) t :=
  (b.at_point ht hg hd).smooth.continuousAt.comp
    (f := fun t => atPath r t g δ) (by unfold atPath;fun_prop)

lemma joint (ht : t ∈ Icc 0 s) (hg : |g| ≤ e) (hd : δ ∈ Icc 0 (r^2)) :
    ContinuousAt (fun y : ℝ × ℝ => P.value r δ y.1 y.2) (g,t) :=
  (b.at_point ht hg hd).smooth.continuousAt.comp
    (f := fun y : ℝ × ℝ => atPath r y.2 y.1 δ) (by unfold atPath;fun_prop)

lemma drift_deriv (ht : t ∈ Icc 0 s) (hg : |g| ≤ e) (hd : δ ∈ Icc 0 (r^2)) :
    HasDerivAt (fun δ => P.value r δ g t) (lastD P.F (atPath r t g δ)) δ :=
  lastD_eq (n := 6) (b.at_point ht hg hd).smooth

lemma base : ∃ δ ∈ Ioo (0:ℝ) (r^2), P.value r δ 0 0 = 0 := by
  have h₁ : P.value r 0 0 0 < 0 := by
    have hh := (b.at_point b.o b.g0 b.d0)
    have hl := hh.high b.scale.1 le_rfl
    have ht := (hh.logLaw b.scale.1).tr
    change P.value r 0 0 0 < -P.TR ((r,0),0)/2+4*A*0 at hl
    change 0 < P.TR ((r,0),0) at ht
    linarith
  have h₂ : 0 < P.value r (r^2) 0 0 := by
    have hh := b.at_point b.o b.g0 (right_mem_Icc.mpr (sq_nonneg r))
    exact lt_trans (show 0 < -P.TR ((r,0),0)+A*r^2 by linarith [b.center])
      (hh.low b.scale.1 (sq_nonneg r))
  exact intermediate_value_Ioo (sq_nonneg r)
    (f := fun δ => P.value r δ 0 0) (fun _ hd =>
      (b.drift_deriv b.o b.g0 hd).continuousAt.continuousWithinAt)
    (show (0:ℝ) ∈ Ioo _ _ from ⟨h₁,h₂⟩)

lemma rises (hd : δ ∈ Icc 0 (r^2)) (hg : |g| ≤ e) :
    ∃ u ∈ Ioo (0:ℝ) s, StrictMonoOn (P.value r δ g) (Icc 0 u) := by
  have h := b.at_point b.o hg hd
  have hp : 0 < P.rise (atPath r 0 g δ) := h.tip b.scale.1 rfl
  have hc : ContinuousAt (fun t => P.rise (atPath r t g δ)) 0 :=
    h.rising.comp (f := fun t => atPath r t g δ) (by unfold atPath;fun_prop)
  apply rising_segment (w := fun t => P.rise (atPath r t g δ)) b.distance.1 hp hc
    (fun y hy => (b.cont hy hg hd).continuousWithinAt)
  intro t ht ht'
  have hl := (b.at_point (Ioo_subset_Icc_self ht) hg hd).passage b.scale.1 ht.1
  exact P.increasing (x := atPath r t g δ) hl.2 ht.1 ht'

lemma bump (hd : δ ∈ Icc 0 (r^2)) (hg : |g| ≤ e) :
    ∃ u ∈ Ioo (0:ℝ) s, P.value r δ g 0 < P.value r δ g u := by
  obtain ⟨u,hu,hm⟩ := b.rises hd hg
  exact ⟨u,hu,hm (left_mem_Icc.mpr hu.1.le) (right_mem_Icc.mpr hu.1.le) hu.1⟩

end Slab
end Setup
end CrossZero.Transition
