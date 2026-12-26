module

public import CrossZero.PathLimits

@[expose] public section

/-! Coalescence is Hausdorff convergence of the two periodic
images in the original plane with its spherical metric. -/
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
variable {i j m : ℝ}
variable {M : ℝ}
namespace Route
variable (b : P.Route A η s e M ε r δ i j m)
include b

lemma merger_limit {v : ℝ → ℝ}
    (h : ∀ g ∈ Ioo i j, v g ∈ Ioo (P.height r δ g s) (P.height r δ g 0) ∧
      (P.family r δ g).root (v g)) :
    Approaches (P.images r δ v) (𝓝[<] j) (P.merger j m r δ) := by
  have hv := (eventually_mem_set.mpr (Ioo_mem_nhdsLT b.order)).mono fun g hg =>
    And.intro (b.central hg) (h g hg)
  have ht := (b.gap_limit nhdsWithin_le_nhds b.right_bound (right_mem_Ioc.mpr b.distance.1)
    hv (fun _ => b.contact_unique)).2
  exact root_limit (f := P.family r δ) (P.family_c _ _).continuous.continuousWithinAt ht
    (hv.mono fun _ h => h.2.2) (by linarith [b.cutoff,b.fold_height]) b.fold_open b.merger_root

theorem coalesce :
    Approaches (P.images r δ (P.mid s m r δ)) (𝓝[<] j) (P.merger j m r δ) ∧
    Approaches (P.images r δ (P.high m r δ)) (𝓝[<] j) (P.merger j m r δ) :=
  ⟨b.merger_limit fun _ hg => ⟨b.mid_inside (b.ml hg),(b.mid_spec (b.ml hg)).2.root⟩,
    b.merger_limit fun _ hg => ⟨b.high_inside hg,(b.high_spec hg).2.root⟩⟩

theorem birth_limit :
    Tendsto (P.distanceOf r δ (P.high m r δ)) (𝓝[>] i) (𝓝 0) ∧
    Tendsto (P.high m r δ) (𝓝[>] i) (𝓝 (P.height r δ i 0)) := by
  apply b.gap_limit nhdsWithin_le_nhds b.left_bound (Ioo_subset_Ioc_self b.middle) _
    (fun _ => b.tip_unique)
  filter_upwards [Ioo_mem_nhdsGT b.order] with g hg
  exact ⟨b.central hg,(b.high_spec hg).1,(b.high_spec hg).2.root⟩

lemma birth_shot (hg : g ∈ Ioo i j) :
    P.distanceOf r δ (P.high m r δ) g ∈ Ioo (0:ℝ) m ∧
    P.height r δ g (P.distanceOf r δ (P.high m r δ) g) = P.high m r δ g ∧
    P.value r δ g (P.distanceOf r δ (P.high m r δ) g) = 0 :=
  b.gap_spec (b.central hg) (b.high_spec hg).1 (b.high_spec hg).2.root (Ioo_subset_Ioc_self b.middle)

end Route
end Setup
end CrossZero.Transition
