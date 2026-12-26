module

public import CrossZero.TriangleSection

@[expose] public section

/-! Differentiating the actual invariant line after horizontal projection
gives a scalar equation on the whole section interval. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc
open Horizontal Fiber
variable {p : Settings} {c k l y τ β a : ℝ} {z : Plane} {K : Set BasePoint} {n : ℕ}

namespace Triangle
variable {b : Chart K n} (h : Triangle c p τ β l)

def proj (b : Chart K n) (c : ℝ) (p : Settings) (z : Plane) := (b.rect (encode c p z)).2.1.u

lemma proj_label (b : Chart K n) (c : ℝ) (p : Settings) (hz : z.1 < 0) :
    proj b c p z = p.m*Section.label b c p z := by rw [proj,Section.rect b c p hz];rfl

include h

lemma proj_zero (b : Chart K n) : proj b c p (line τ l 0) = p.m*l := by
  have hl := h.sign
  have hr : ratio (line τ l 0) = l := by simp only [ratio,line,base,mul_zero,add_zero];field_simp
  have he := b.rect_graph c (atFoot (p,l))
  have hh : graph b.A (c,atFoot (p,l)) = 0 := by
    simp [graph,value,pre,atFoot,h.drift]
  rw [hh] at he
  rw [proj,encode,hr,show verticalScale (line τ l 0) = 0 by simp [verticalScale,line],he]
  rfl

lemma slow (b : Chart K n) (hz : z.1 < 0) :
    b.pi (c,atFoot (p,Section.label b c p z)) =
      c^2*((proj b c p z-p.m*l)*(p.m*(Section.label b c p z+l-β))) := by
  rw [← Chart.speedIn,Chart.speedIn_exact _ _ _ (Section.label_pos b c p hz).le,
    proj_label b c p hz,h.drift,h.poly,h.low]
  ring

lemma projected (hy : 0 < base τ y)
    (hv : b.Valid (encode c p (line τ l y))) :
    ∃ D : ℝ, HasDerivAt (fun t => proj b c p (line τ l t)) D y ∧
      -y*D = c^2*((proj b c p (line τ l y)-p.m*l)*
       (p.m*(Section.label b c p (line τ l y)+l-β)))*proj b c p (line τ l y) := by
  have hz := line_left h.sign hy
  have hi : Jet (proj b c p) (line τ l y) (ratio (line τ l y) • scaled c p (line τ l y))
      ((b.model (b.rect (encode c p (line τ l y)))).2.1.u) :=
    (hv.forward.comp (encode_jet h.drift hz)).snd.fst.snd.fst
  refine ⟨_,hi.diff.hasFDerivAt.comp_hasDerivAt y (line_deriv τ l y),?_⟩
  have he := hi.eq
  rw [h.tangent,smul_smul,← mul_assoc,ratio_mul hz,neg_one_mul,map_smul,smul_eq_mul,
    Section.rect b c p hz,Chart.model_eq] at he
  rw [he,h.slow b hz |>.symm,proj_label b c p hz]
  rfl

end Triangle
end CrossZero.UpperArc
