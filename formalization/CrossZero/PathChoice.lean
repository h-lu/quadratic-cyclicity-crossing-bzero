module

public import CrossZero.PathMatch

@[expose] public section

/-! A single drift, chosen strictly below the central matching value.
It gives opposite signs at the endpoint and at an interior turn. -/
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

structure Fixed (P : Setup) (Q A η s e r δ : ℝ) : Prop extends P.Slab Q A η s e r where
  chosen : δ ∈ Ioo 0 (r^2)
  large : P.TR ((r,0),0) < 8*A*δ
  small : A*δ < P.TR ((r,0),0)
  negative : P.value r δ 0 0 < 0
  positive : ∃ t ∈ Ioo (0:ℝ) s, 0 < P.value r δ 0 t

lemma Slab.choose (b : P.Slab Q A η s e r) : ∃ δ, P.Fixed Q A η s e r δ := by
  obtain ⟨δ,hδ,he⟩ := b.base
  have hd := Ioo_subset_Icc_self hδ
  obtain ⟨t,ht,hp⟩ := b.bump hd b.g0
  rw [he] at hp
  have h := b.at_point b.o b.g0 hd
  have h₁ : -P.TR ((r,0),0)+A*δ < P.value r δ 0 0 := h.low b.scale.1 hd.1
  have h₂ : P.value r δ 0 0 < -P.TR ((r,0),0)/2+4*A*δ := h.high b.scale.1 hd.1
  have hn := (Chords.signs_of_deriv_pos (b.drift_deriv b.o b.g0 hd) h.drift).1
  have ht' := (b.drift_deriv (Ioo_subset_Icc_self ht) b.g0 hd).continuousAt
  have ha : ContinuousAt (fun d => 8*A*d) δ := by fun_prop
  have hb : ContinuousAt (fun d => A*d) δ := by fun_prop
  have hs : ∀ᶠ d in 𝓝 δ, d ∈ Ioo 0 (r^2) ∧ P.TR ((r,0),0) < 8*A*d ∧
      A*d < P.TR ((r,0),0) ∧ 0 < P.value r d 0 t := by
    exact (eventually_mem_set.mpr (Ioo_mem_nhds hδ.1 hδ.2)).and
      ((ha.eventually (lt_mem_nhds (by linarith : P.TR ((r,0),0) < 8*A*δ))).and
        ((hb.eventually (gt_mem_nhds (by linarith : A*δ < P.TR ((r,0),0)))).and
          (ht'.eventually (lt_mem_nhds hp))))
  obtain ⟨d,hz,hd',hl,hr,ht'⟩ := (hn.and (hs.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨d,b,hd',hl,hr,hz.trans_eq he,t,ht,ht'⟩

namespace Fixed
variable (b : P.Fixed Q A η s e r δ)
include b

lemma chosen' : δ ∈ Icc 0 (r^2) := Ioo_subset_Icc_self b.chosen

lemma before : 0 < P.value r δ (-e) 0 := by
  have h := (b.at_point b.o (g := -e) (by rw [abs_neg,abs_of_pos b.width.1]) b.chosen').low
    b.scale.1 b.chosen.1.le
  have hp := mul_pos b.a b.chosen.1
  exact lt_trans (show 0 < -P.TR ((r,0),-e)+A*δ by linarith [b.left,b.large]) h

lemma below (hg : |g| ≤ e) : P.value r δ g s < 0 := by
  have h := (b.at_point (right_mem_Icc.mpr b.distance.1.le) hg b.chosen').high
    b.scale.1 b.chosen.1.le
  have hp := mul_pos b.a b.chosen.1
  exact lt_trans h (show -P.TR ((r,s),g)/2+4*A*δ < 0 by linarith [b.edge g hg,b.small])

lemma after (ht : t ∈ Icc 0 s) : P.value r δ e t < 0 := by
  have he : |e| ≤ e := (abs_of_pos b.width.1).le
  have h := (b.at_point ht he b.chosen').high b.scale.1 b.chosen.1.le
  have hm : P.TR ((r,0),e) ≤ P.TR ((r,t),e) := (b.mono he).monotoneOn b.o ht ht.1
  have hp := mul_pos b.a b.chosen.1
  exact lt_trans h (show -P.TR ((r,t),e)/2+4*A*δ < 0 by linarith [b.right,b.small])

lemma partial_g (ht : t ∈ Icc 0 s) (hg : |g| ≤ e) (hz : P.value r δ g t ≤ 0) :
    HasDerivAt (fun u => P.value r δ u t) (Dg P.F (atPath r t g δ)) g ∧
      Dg P.F (atPath r t g δ) < 0 := by
  have hh := b.at_point ht hg b.chosen'
  exact ⟨Dg_eq (n := 6) hh.smooth,hh.direction b.scale.1 b.chosen.1.le hz⟩

end Fixed
end Setup
end CrossZero.Transition
