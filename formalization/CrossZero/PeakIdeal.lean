module

public import CrossZero.PeakTriangle
public import CrossZero.PeakDrift

@[expose] public section

/-! The mixed coefficient belongs to the ideal of the two centres.
The smooth factors are defined in an open neighbourhood. The identity
only uses the physical side of the scale and time variables. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Peak
open Horizontal Saddle
variable {a c v : ℝ} {K : Set BasePoint} {J N : ℕ}
  {b : Chart K (8+1)} {w : Weight b (N+1)} {x : Family}
variable {p : Settings} {z : Zoom}


open Defect Fiber Center
variable {f : Shot w c v a J} {g : Shot w c v (-a) J}

lemma reflected_axis (c : ℝ) (y : Triple) (G : ℝ) :
    revZ (normalized c y 0 G 0 0) = normalized c y 0 G 0 0 :=
  revZ_fixed rfl (by simp [normalized,Center.normal,Settings.b]) rfl

def centerMixed (f : Shot w c v a J) (g : Shot w c v (-a) J) :=
  mixed f g ∘ chartZ c

lemma centerMixed_c (f : Shot w c v a J) (g : Shot w c v (-a) J) (G A : ℝ) :
    ContDiffAt ℝ 6 (centerMixed f g) (origin a (-1) 0 G A,0) := by
  have he := (coeffs_c (p := profile a (-1) G A) rfl rfl f g).2.2
  rw [← chartZ_origin c] at he
  exact he.comp _ (chartZ_c _ _ _ _ _ _ 6)

lemma sliceMixed_c (f : Shot w c v a J) (g : Shot w c v (-a) J) (G A : ℝ) :
    ContDiffAt ℝ 6 (slice (centerMixed f g)) (origin a (-1) 0 G A) :=
  (centerMixed_c f g G A).comp _ (f := fun x => (x,0)) (contDiffAt_id.prodMk contDiffAt_const)

theorem mixed_factors (h : Match f g) (G A : ℝ) :
    ∃ U V H : Data → ℝ, ContDiffAt ℝ 4 U (origin a (-1) 0 G A,0) ∧
      ContDiffAt ℝ 4 V (origin a (-1) 0 G A,0) ∧
      ContDiffAt ℝ 4 H (origin a (-1) 0 G A,0) ∧
      ∀ᶠ x in 𝓝 (origin a (-1) 0 G A,(0:ℝ)), x.1.1.1.1 ∈ conePos →
        mixed f g (chartZ c x) = x.1.2*U x+coef x.1*V x+x.2*H x := by
  let p := basePt (-1) 0
  let R := centerMixed f g
  let F (x : Two Triple) := R ((x,0),0)
  have hc (G : ℝ) : ContDiffAt ℝ (3+3:ℕ) F ((p,a),G) :=
    (sliceMixed_c f g G 0).comp _ (f := fun x => (x,0)) (contDiffAt_id.prodMk contDiffAt_const)
  have hz : ∀ᶠ x : Two Triple in 𝓝 ((p,a),G), x.1.1 ∈ conePos → F (x.1,0) = 0 := by
    filter_upwards [continuousAt_fst.eventually (mixed_zero f g)] with x hx hm
    exact hx hm
  have hs : a = 0 → ∀ᶠ x : Two Triple in 𝓝 ((p,a),G), x.1.1 ∈ conePos →
      F ((x.1.1,0),x.2) = 0 ∧ F ((x.1.1,0),0) = 0 := by
    intro ha
    exact Eventually.of_forall fun x _ => ⟨(h.equal ha (reflected_axis c x.1.1 x.2)).2.1,
      (h.equal ha (reflected_axis c x.1.1 0)).2.1⟩
  obtain ⟨V,hV,he⟩ := two_factors (hc G) (hc 0) hz hs
  have hU := divide_smooth (n := 4) (p := ((p,a),G)) (t := A) (sliceMixed_c f g G A)
    (sliceMixed_c f g G 0)
  have hH := divide_smooth_zero (n := 4) (p := origin a (-1) 0 G A) (centerMixed_c f g G A)
  refine ⟨fun x => divide (slice R) x.1,fun x => V x.1.1,divide R,
    (hU.of_le (by norm_num : (4:ℕ∞ω) ≤ (↑(4+1:ℕ):ℕ∞ω))).comp (origin a (-1) 0 G A,(0:ℝ))
      (f := @Prod.fst Axes ℝ) contDiffAt_fst,hV.comp (origin a (-1) 0 G A,(0:ℝ)) (f := fun x : Data => x.1.1)
      contDiffAt_fst.fst,hH.of_le (by norm_num),?_⟩
  filter_upwards [continuousAt_fst.fst.eventually he] with x hx hm
  change R x = _ + x.2*divide R x
  rw [divide_mul,divide_mul,coef,← hx hm]
  unfold F slice
  ring

end CrossZero.UpperArc.Peak
