module

public import CrossZero.PathTrack

@[expose] public section

/-! Global labels for the inner, middle and newly born cycles.
The first two labels include the homoclinic parameter. -/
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

def low (P : Setup) (M s r δ g : ℝ) := pick (P.family r δ g) M (P.height r δ g s)
def mid (P : Setup) (s m r δ g : ℝ) :=
  pick (P.family r δ g) (P.height r δ g s) (P.height r δ g m)
def high (P : Setup) (m r δ g : ℝ) :=
  pick (P.family r δ g) (P.height r δ g m) (P.height r δ g 0)

def images (P : Setup) (r δ : ℝ) (v : ℝ → ℝ) (g : ℝ) :=
  (P.family r δ g).rootOrbit (v g)
def merger (P : Setup) (j m r δ : ℝ) := (P.family r δ j).rootOrbit (P.height r δ j m)


namespace Route
variable (b : P.Route A η s e M ε r δ i j m)
include b

lemma height_on {S : Set ℝ} (h : ∀ g ∈ S, |g| ≤ e) (t : ℝ) :
    ContinuousOn (fun g => P.height r δ g t) S :=
  fun g hg => ((P.height_c (b.cuts _ (h g hg)).smooth t).continuousAt.comp
    (f := fun g => (g,t)) (by fun_prop)).continuousWithinAt

lemma low_track : Tracks (P.family r δ) (P.images r δ (P.low M s r δ)) (Icc (-e) e) :=
  single_tracks (P.family_c _ _) continuousOn_const
    (b.height_on (fun _ h => abs_le.mpr h) s) (fun _ h => b.inner (abs_le.mpr h))

lemma mid_bound (hg : g ∈ Ico (-e) j) : |g| ≤ e :=
  abs_le.mpr ⟨hg.1,(hg.2.trans b.last.2).le⟩

lemma mid_track : Tracks (P.family r δ) (P.images r δ (P.mid s m r δ)) (Ico (-e) j) :=
  single_tracks (P.family_c _ _) (b.height_on (fun _ => b.mid_bound) s)
    (b.height_on (fun _ => b.mid_bound) m) (fun _ => b.mid_single)

lemma high_track : Tracks (P.family r δ) (P.images r δ (P.high m r δ)) (Ioo i j) :=
  single_tracks (P.family_c _ _) (b.height_on (fun _ => b.central) m)
    (b.height_on (fun _ => b.central) 0) (fun _ => b.last_single)

lemma low_spec (hg : |g| ≤ e) :
    P.low M s r δ g ∈ Ioo M (P.height r δ g s) ∧
      (P.family r δ g).simpleRoot (P.low M s r δ g) :=
  ⟨(b.inner hg).spec.1,(b.inner hg).spec.2.1⟩

lemma mid_spec (hg : g ∈ Ico (-e) j) :
    P.mid s m r δ g ∈ Ioo (P.height r δ g s) (P.height r δ g m) ∧
      (P.family r δ g).simpleRoot (P.mid s m r δ g) :=
  ⟨(b.mid_single hg).spec.1,(b.mid_single hg).spec.2.1⟩

lemma high_spec (hg : g ∈ Ioo i j) :
    P.high m r δ g ∈ Ioo (P.height r δ g m) (P.height r δ g 0) ∧
      (P.family r δ g).simpleRoot (P.high m r δ g) :=
  ⟨(b.last_single hg).spec.1,(b.last_single hg).spec.2.1⟩

lemma ml (hg : g ∈ Ioo i j) : g ∈ Ico (-e) j := ⟨(b.birth.1.trans hg.1).le,hg.2⟩

lemma mid_inside (hg : g ∈ Ico (-e) j) :
    P.mid s m r δ g ∈ Ioo (P.height r δ g s) (P.height r δ g 0) :=
  Ioo_subset_Ioo le_rfl (b.between (b.mid_bound hg) b.middle).2.le (b.mid_spec hg).1

lemma high_inside (hg : g ∈ Ioo i j) :
    P.high m r δ g ∈ Ioo (P.height r δ g s) (P.height r δ g 0) :=
  Ioo_subset_Ioo (b.between (b.central hg) b.middle).1.le le_rfl (b.high_spec hg).1

lemma merger_root : (P.family r δ j).root (P.height r δ j m) :=
  ⟨b.fold_open.1,b.fold_open.passes,b.fold_value⟩

lemma merger_max : Qmax (P.merger j m r δ) = P.height r δ j m :=
  (b.merger_root.orbit (by linarith [b.fold_height,b.cutoff])).2

end Route
end Setup
end CrossZero.Transition
