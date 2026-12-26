module

public import CrossZero.EquatorCenters

@[expose] public section

/-! Smooth division at both center loci for the physical numerator.
The coefficients can be evaluated at arbitrarily small positive
reciprocal heights even when both odd parameters vanish. -/
noncomputable section
open Set Filter Topology Real
open scoped ContDiff
namespace CrossZero.UpperArc.Equator
open Horizontal Saddle
variable {a c v M s : ℝ} {K : Set BasePoint} {N : ℕ}
    {b : Chart K (8+1)} {w : Weight b (N+1)} {p : Settings} {x : Family}
variable {z : Zoom}
variable {f : Leg w c v a} {g : Leg w c v (-a)}
open Center
variable {A G α k : ℝ}
open Defect Fiber
variable (f g)

def linear := divide (slice (central f g))
def drift := divide (central f g)
def core (x : Two Triple) := central f g ((x,0),0)

lemma slice_c (G A : ℝ) : ContDiffAt ℝ 7 (slice (central f g)) (origin a 1 0 G A) :=
  (central_c f g G A).comp _ (f := fun x => (x,0)) (contDiffAt_id.prodMk contDiffAt_const)

lemma linear_c (G A : ℝ) : ContDiffAt ℝ 5 (linear f g) (origin a 1 0 G A) :=
  divide_smooth (n := 4) (p := ((basePt 1 0,a),G)) (t := A)
    ((slice_c f g G A).of_le (by norm_num)) ((slice_c f g G 0).of_le (by norm_num))

lemma drift_c (G A : ℝ) : ContDiffAt ℝ 5 (drift f g) (origin a 1 0 G A,0) :=
  divide_smooth_zero (n := 4) (p := origin a 1 0 G A) ((central_c f g G A).of_le (by norm_num))

lemma factors (ha : |a| < 2) (hm : a = 0 → f.U = g.U) (G : ℝ) :
    ∃ V : Two Triple → ℝ, ContDiffAt ℝ 4 V ((basePt 1 0,a),G) ∧
      ∀ᶠ x in 𝓝 ((basePt 1 0,a),G), x.1.1 ∈ Sector →
        core f g x = x.1.2*x.2*V x := by
  have hc (G : ℝ) : ContDiffAt ℝ (4+3:ℕ) (core f g) ((basePt 1 0,a),G) :=
    (slice_c f g G 0).comp _ (f := fun x => (x,0)) (contDiffAt_id.prodMk contDiffAt_const)
  refine two_factors (n := 3) ((hc G).of_le (by norm_num)) ((hc 0).of_le (by norm_num)) ?_ ?_
  · filter_upwards [continuousAt_fst.eventually (central_zero f g ha)] with x hx hx'
    exact hx hx'
  · intro h
    exact Eventually.of_forall fun x hx => ⟨central_symmetric f g (hm h) _ _ hx.1,
      central_symmetric f g (hm h) _ _ hx.1⟩

lemma linear_face (G A : ℝ) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), linear f g (origin a 1 s G A) = -1 := by
  have ht : Tendsto (fun s : ℝ => (a,s)) (𝓝[>] 0) (𝓝 (a,0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (continuousAt_const.prodMk continuousAt_id)
  filter_upwards [ht.eventually (central_face f g),self_mem_nhdsWithin] with s he hs
  by_cases hA : A = 0
  · subst A
    unfold linear divide
    rw [ite_eq_left (show (origin a 1 s G 0).2 = 0 from rfl)]
    have hd := ((hasDerivAt_id' (0:ℝ)).neg.sub_const (a*G*slopeS a 1 (1/s)))
    exact (hd.congr_of_eventuallyEq (f₁ := fun t => central f g (origin a 1 s G t,0))
      (Eventually.of_forall (he hs G))).deriv
  · apply mul_left_cancel₀ hA
    change (origin a 1 s G A).2 * divide _ _ = _
    rw [divide_mul]
    change central f g (origin a 1 s G A,0) - central f g (origin a 1 s G 0,0) = _
    rw [he hs,he hs]
    ring

end CrossZero.UpperArc.Equator
