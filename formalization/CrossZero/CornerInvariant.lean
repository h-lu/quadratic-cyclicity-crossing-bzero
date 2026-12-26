module

public import CrossZero.CornerJoin
public import CrossZero.TriangleBridge

@[expose] public section

/-! Exact tangent identity for the right invariant line in the
signed reciprocal coordinate. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Corner
open Horizontal Fiber Saddle
variable {c s t u v a w κ y : ℝ} {p : Settings} {x : Family} {z : Plane}

variable {r : Frame c}

variable {e : End c} {g : Graph c} {d : Factor e r.g}

abbrev rightP := atLimit (-1) 0
abbrev start := Triangle.start (-1) 0 1
variable {l τ β : ℝ}

@[simp] lemma flip_origin : origin.flip = rightP := by
  simp [origin,rightP,atLimit,Settings.flip,Settings.a,Settings.m,Settings.g,Settings.b,Settings.k,
    Settings.δ]
@[simp] lemma flip_right : rightP.flip = origin := by rw [← flip_origin,Settings.flip_flip]

lemma flip_t : Tendsto Settings.flip (𝓝 rightP) (𝓝 origin) := by
  simpa only [flip_right] using (Settings.flip_c (n := 1)).continuous.tendsto rightP

section
variable (h : Triangle c p τ β l)
include h

lemma line_force (t : ℝ) :
    H c (p.flip,t) = (t+τ)*(1+(c*p.m)^2*(τ-t)) := by
  simp [H,Equator.force,Peak.n,Peak.d,h.drift,h.high];ring

lemma line_ratio : (1+2*(c*p.m)^2*τ)*(β*l-l^2) = τ := by
  have hh := h.corner
  rw [h.poly] at hh
  apply mul_left_cancel₀ (pow_ne_zero 2 h.scale.ne')
  linear_combination hh

lemma tangent_line (t : ℝ) :
    G c (p.flip,t) ((t+τ)/l) = t*((t+τ)/l)/l := by
  rw [G,line_force h]
  have hl := h.sign
  simp [C,A,Peak.B,Peak.b,Peak.d,h.drift,h.low,h.trace,h.poly]
  field_simp
  linear_combination -(t+τ)*(line_ratio h)

end

namespace Graph
variable (g : Graph c)

def offset (p : Settings) (τ l t : ℝ) := g.curve (p.flip,t)-(t+τ)/l
def cof (p : Settings) (τ l t : ℝ) :=
  C c p.flip*(g.curve (p.flip,t)+(t+τ)/l)-A c (p.flip,t)-t/l

lemma offset_d (p : Settings) (τ l t : ℝ) :
    HasDerivAt (g.offset p τ l) (lastD g.curve (p.flip,t)-1/l) t :=
  (lastD_eq (n := 18) g.curve_c.contDiffAt (x := (p.flip,t))).sub
    (((hasDerivAt_id' t).add_const τ).div_const l)

lemma equation (h : Triangle c p τ β l)
    (he : t*g.curve (p.flip,t)*lastD g.curve (p.flip,t) =
      G c (p.flip,t) (g.curve (p.flip,t))) :
    t*g.curve (p.flip,t)*(lastD g.curve (p.flip,t)-1/l) = g.cof p τ l t * g.offset p τ l t := by
  have hh := tangent_line h t
  simp only [cof,offset,G] at *
  linear_combination he + hh

lemma cof_neg : ∀ᶠ x : Triangle.Info × ℝ in 𝓝 (start,0),
    g.cof x.1.1 x.1.2.1 x.1.2.2.2 x.2 < 0 := by
  have hh : ContinuousAt (fun x : Triangle.Info × ℝ =>
      g.cof x.1.1 x.1.2.1 x.1.2.2.2 x.2) (start,0) := by
    have hg := g.curve_c.continuous
    have ha := (A_c (r := 1) c).continuous
    have hC := (C_c (r := 1) c).continuous
    have hf := (Settings.flip_c (n := 1)).continuous
    unfold cof
    fun_prop (disch := exact one_ne_zero)
  exact hh.eventually (gt_mem_nhds (show g.cof rightP 0 1 0 < 0 by
    rw [cof,flip_right,show g.curve (origin,0) = 0 from g.curve_tip];norm_num))

end Graph
end CrossZero.UpperArc.Corner
