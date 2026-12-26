module

public import CrossZero.TwinPassage

@[expose] public section

/-! Smooth extended denominators and the derivative of the true
test on the live side of the simultaneous stop. -/
noncomputable section
open Set Filter Topology
namespace CrossZero.UpperArc.Twin
open Horizontal
variable {N : ℕ} {v c a k T M s t y β γ : ℝ} {x : Data}
  {b : Chart (outer M) (3+1)} {w : Weight b (N+1)}

def leftP (f : Side w c v a k T) (x : Data) := f.reduced (Z x)
def rightP (g : Side w c v a k T) (x : Data) := g.reduced (revZ (Z x))
def score (c : ℝ) (x : Data) (t : ℝ) := testD c (zoomAt x t)

lemma leftP_c (f : Side w c v a k T) (β γ : ℝ) :
    ContDiffAt ℝ 3 (leftP f) (ref a k β γ T) :=
  (f.reduced_c (p := bounded a k β γ) rfl).comp _ (f := Z) Z_c.contDiffAt

lemma rightP_c (g : Side w c v (-a) k T) (β γ : ℝ) :
    ContDiffAt ℝ 3 (rightP g) (ref a k β γ T) :=
  (g.reduced_c (p := (bounded a k β γ).flip) (by simp [bounded,Settings.δ])).comp
    _ (f := revZ ∘ Z) (revZ_c.comp Z_c).contDiffAt

lemma leftP_zero (h : Touch (bounded a k β γ) T) (f : Side w c v a k T) :
    leftP f (ref a k β γ T) = 0 := by
  have he : leftP f (ref a k β γ T) = leading (bounded a k β γ,foot a k T) :=
    f.reduced0 (p := bounded a k β γ) rfl
  rw [he,leading,show (bounded a k β γ).m = 1 from rfl,one_mul]
  change quadratic (bounded a k β γ) (foot (bounded a k β γ).a (bounded a k β γ).k T) = _
  rw [h.left,sub_self,zero_mul]

lemma rightP_zero (h : Touch (bounded a k β γ) T) (g : Side w c v (-a) k T) :
    rightP g (ref a k β γ T) = 0 := by
  let p := bounded a k β γ
  have he : rightP g (ref a k β γ T) = leading (p.flip,foot (-a) k T) :=
    g.reduced0 (p := p.flip) (by simp [p,bounded,Settings.δ])
  rw [he,leading,show p.flip.m = 1 from rfl,one_mul]
  change quadratic (bounded a k β γ).flip (foot (-(bounded a k β γ).a) (bounded a k β γ).k T) = _
  rw [h.right,sub_self,zero_mul]

lemma score_deriv {f : Side w c v a k T} {g : Side w c v (-a) k T}
    (hr : 0 < radius x) (h : Both f g (zoom (zoomAt x t))) :
    0 < leftP f (level x t) ∧ 0 < rightP g (level x t) ∧
    ∃ d, HasDerivAt (score c x) d t ∧
      d * (leftP f (level x t)*rightP g (level x t)) = numerator f g (zoomAt x t) := by
  let z := zoomAt x t
  have hd : 0 < scaleD c z := pow_pos (mul_pos f.exit.scale hr) 2
  have he : g.reduced (revZ z) = g.P (scaleD c z) (swap (zoom z)) := by
    rw [g.P_eq (z := revZ z) hr (by rw [revZ_zoom];exact h.2),revZ_zoom]
    rfl
  have hl := h.1.P_pos hd
  have hu := h.2.P_pos hd
  have h₁ := h.1.action_partial hd
  have h₂ := h.2.action_partial hd
  refine ⟨(f.P_eq (z := z) hr h.1).trans_gt hl,he.trans_gt hu,
    g.gradient (scaleD c z) (swap (zoom z))-f.gradient (scaleD c z) (zoom z),?_,?_⟩
  · refine (h₂.sub h₁).congr_of_eventuallyEq ?_
    have ht : ContinuousAt (fun u => zoom (zoomAt x u)) t := by
      unfold zoomAt;exact (zoom_c (s := 1)).continuous.continuousAt.comp
        (f := fun u => (radius x,setting x,u)) (by fun_prop)
    filter_upwards [ht.eventually h.near] with u hu'
    rw [score,testD,← actual_zoom,heightQ,hu'.action]
    rfl
  · change (g.gradient (scaleD c z) (swap (zoom z))-f.gradient (scaleD c z) (zoom z)) *
      (f.reduced z*g.reduced (revZ z)) = numerator f g z
    rw [numerator,he,f.P_eq hr h.1,revZ_zoom,Side.gradient,Side.gradient]
    dsimp only [z] at hl hu ⊢
    field_simp
    ring

end CrossZero.UpperArc.Twin
