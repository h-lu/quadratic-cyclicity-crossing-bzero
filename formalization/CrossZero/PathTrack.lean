module

public import CrossZero.PathFold

@[expose] public section

/-! On an interval with continuously moving ends, uniqueness of a
simple root glues the local implicit functions. This tracks both
the smooth maximum and the whole original orbit. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Transition
open Horizontal UpperArc
variable {a c h r v t y u g δ s β ε γ ξ θ Q : ℝ} {p : Settings}
open Saddle
variable {x : Full} {z : Arg}

def Approaches (Γ : ℝ → Orbit) (F : Filter ℝ) (C : Orbit) :=
  Tendsto (fun g => cycleHausdorffDist (Γ g) (poincareEmbed '' C)) F (𝓝 0)

structure Tracks (f : ℝ → Params) (Γ : ℝ → Orbit) (S : Set ℝ) : Prop where
  simple : ∀ g ∈ S, IsLimitCycle (f g).field (Γ g) ∧ IsHyperbolic (f g).field (Γ g)
  smooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun g => Qmax (Γ g)) S
  images : ∀ g ∈ S, Approaches Γ (𝓝[S] g) (Γ g)

lemma Tracks.reparam {f : ℝ → Params} {Γ : ℝ → Orbit} {S T : Set ℝ}
    (hf : Tracks f Γ S) {v : ℝ → ℝ} (hv : ContDiff ℝ (⊤ : ℕ∞) v) (h : MapsTo v T S) :
    Tracks (f ∘ v) (Γ ∘ v) T := by
  refine ⟨fun _ hx => hf.simple _ (h hx),hf.smooth.comp hv.contDiffOn h,?_⟩
  exact fun x hx => (hf.images _ (h hx)).comp
    (hv.continuous.continuousWithinAt.tendsto_nhdsWithin h)

lemma root_limit {f : ℝ → Params} {v : ℝ → ℝ} {F : Filter ℝ} {p : Params}
    (hf : Tendsto f F (𝓝 p)) (hv : Tendsto v F (𝓝 y))
    (hs : ∀ᶠ g in F, (f g).root (v g)) (hy : 1/2 < y) (ho : p.openTurn y) (hr : p.root y) :
    Approaches (fun g => (f g).rootOrbit (v g)) F (p.rootOrbit y) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hs,(hf.prodMk_nhds hv).eventually (hr.close_images hy ho hε)] with g hg h
  rw [Real.dist_eq,_root_.sub_zero,abs_of_nonneg (show 0 ≤ cycleHausdorffDist _ _ from
    Metric.hausdorffDist_nonneg)]
  exact h hg

namespace Setup

variable {P : Setup} {A η e : ℝ}
variable {i j m : ℝ}
variable {M : ℝ}


def pick (p : Params) (l u : ℝ) := Classical.epsilon fun y =>
  y ∈ Ioo l u ∧ p.simpleRoot y ∧ ∀ x ∈ Ioo l u, p.f x = 0 → x = y

lemma Single.spec {p : Params} {l : ℝ} (h : Single p l u) :
    pick p l u ∈ Ioo l u ∧ p.simpleRoot (pick p l u) ∧
      ∀ x ∈ Ioo l u, p.f x = 0 → x = pick p l u := Classical.epsilon_spec h

theorem single_tracks {f : ℝ → Params} {l u : ℝ → ℝ} {S : Set ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hl : ContinuousOn l S) (hu : ContinuousOn u S)
    (hs : ∀ g ∈ S, Single (f g) (l g) (u g)) :
    Tracks f (fun g => (f g).rootOrbit (pick (f g) (l g) (u g))) S := by
  let v := fun g => pick (f g) (l g) (u g)
  have hr (g) (hg : g ∈ S) : (f g).simpleRoot (v g) := (hs g hg).spec.2.1
  have hh : ContDiffOn ℝ (⊤ : ℕ∞) v S := by
    intro g hg
    obtain ⟨w,hw,hc,he,_⟩ := (hr g hg).continue_height
    have h : ContDiffAt ℝ (⊤ : ℕ∞) (w ∘ f) g := hc.comp g hf.contDiffAt
    have ht : Tendsto (w ∘ f) (𝓝[S] g) (𝓝 (v g)) := by rw [← hw];exact h.continuousAt.continuousWithinAt
    apply h.contDiffWithinAt.congr_of_eventuallyEq_of_mem _ hg
    have hm := (hs g hg).spec.1
    filter_upwards [self_mem_nhdsWithin,(hl g hg).tendsto.eventually_lt ht hm.1,
      ht.eventually_lt (hu g hg).tendsto hm.2,hf.continuous.continuousWithinAt.eventually he]
      with x hx hx₁ hx₂ hx₃
    exact ((hs x hx).spec.2.2 _ ⟨hx₁,hx₂⟩ hx₃.2.root.2.2).symm
  refine ⟨fun g hg => ⟨(hr g hg).spec.1,(hr g hg).spec.2.1⟩,
    hh.congr (fun g hg => (hr g hg).spec.2.2),?_⟩
  intro g hg
  exact root_limit (f := f) (v := v) hf.continuous.continuousWithinAt
    (hh.continuousOn g hg) (eventually_mem_set.mpr self_mem_nhdsWithin |>.mono
      fun _ hx => (hr _ hx).root) (hr g hg).1 (hr g hg).2.1 (hr g hg).root

end Setup
end CrossZero.Transition
