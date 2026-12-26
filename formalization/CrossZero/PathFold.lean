module

public import CrossZero.PathUnfold

@[expose] public section

/-! The fold parameter is B itself. Both derivatives refer to
the first return from the fixed line x=0, q<1/2. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.Transition
open Horizontal UpperArc
variable {a c h r v t y u g δ s β ε γ ξ θ Q : ℝ} {p : Settings}
open Saddle
variable {x : Full} {z : Arg}

def line (k α b δ B : ℝ) : Params := (B,k,α,b,δ)
def sweep (h δ : ℝ) := line (-h^2) h (-μ*h) δ

lemma line_c (k α b δ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (line k α b δ) := by
  unfold line;fun_prop

lemma sweep_exact (h δ B : ℝ) :
    (sweep h δ B).field-X_B B = (sweep h δ 0).field-X_B 0 :=
  Y_sub_base B (-h^2) h (-μ*h) δ

namespace Setup
variable {P : Setup} {A η e i j m M : ℝ}

namespace Route
variable (b : P.Route A η s e M ε r δ i j m)
include b

lemma fold_open : (P.family r δ j).openTurn (P.height r δ j m) :=
  (b.shot b.right_bound (Ioo_subset_Ioc_self b.middle)).1

lemma fold_height : M < P.height r δ j m :=
  (b.cuts j b.right_bound).mark.trans (b.between b.right_bound b.middle).1

lemma fold_motion : DifferentiableAt ℝ (fun g => P.height r δ g m) j :=
  ((P.height_c (b.cuts j b.right_bound).smooth m).differentiableAt (by norm_num)).comp
    (f := fun g => (g,m)) j (by fun_prop)

lemma fold_deriv : deriv (fun g => (P.family r δ g).f (P.height r δ g m)) j < 0 := by
  have he : (fun g => (P.family r δ g).f (P.height r δ g m)) =ᶠ[𝓝 j]
      (fun g => P.F (slice (atPath r m j δ) g)) := by
    filter_upwards [Ioo_mem_nhds (b.birth.1.trans b.order) b.last.2] with g hg
    exact (b.shot (abs_le.mpr (Ioo_subset_Icc_self hg)) (Ioo_subset_Ioc_self b.middle)).2
  exact he.deriv_eq.trans_lt b.transverse

theorem nondegenerate_fold :
    Nondegenerate (sweep (P.c*r) δ) ((P.c*r)^2*j)
      ((P.family r δ j).rootOrbit (P.height r δ j m)) := by
  have hd : HasDerivAt (fun g => (P.c*r)^2*g) ((P.c*r)^2) j := by
    simpa using (hasDerivAt_id' j).const_mul ((P.c*r)^2)
  exact nondegenerate (F := sweep (P.c*r) δ) (H := fun g => P.height r δ g m)
    (line_c _ _ _ _) hd (sq_pos_of_pos (mul_pos P.pos b.scale.1)) b.fold_motion
    b.fold_open (by linarith [b.fold_height,b.cutoff]) b.fold_value b.stationary
    b.fold.2.1 b.fold.1 b.fold_deriv

end Route
end Setup
end CrossZero.Transition
