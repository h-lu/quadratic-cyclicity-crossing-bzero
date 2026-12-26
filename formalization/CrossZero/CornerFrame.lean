module

public import CrossZero.CornerProjection

@[expose] public section

/-! Local inverse, tangent map and exact equations in both
directions at the remaining corner. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Corner
open Horizontal Fiber Saddle
variable {c s t u v a w κ y : ℝ} {p : Settings} {x : Family} {z : Plane}

namespace Graph.Correction
variable {g : Graph c} (f : Correction g)

def rect := g.flatten f.b

lemma smooth_rect : ContDiff ℝ 17 f.rect :=
  contDiff_fst.prodMk ((contDiff_snd.fst.mul f.smooth.fst.exp).prodMk
    ((g.delta_c.of_le (by norm_num)).mul f.smooth.snd.exp))

@[simp] lemma b0 : f.b zeroX = 0 := by
  have h := f.fixed tip
  rw [g.curve_tip] at h
  exact h

@[simp] lemma rect0 : f.rect zeroX = zeroX := by
  simp only [rect,flatten,g.delta0,zero_mul,zeroX]

@[simp] lemma on_graph (x : Family) : f.rect (x.1,x.2,g.curve x) = (x.1,x.2,0) := by
  simp [rect,flatten,f.fixed x,delta,position]

lemma origin_jet (t u : ℝ) : Jet f.rect zeroX (0,t,u) (0,t,u-t) := by
  have hi := Jet.identity zeroX ((0:Settings),t,u)
  have hg := (Jet.last (p := origin) (x := 0) (v := t)
    (g.curve_c.differentiable (by norm_num) _)).comp (f := position) (x := zeroX)
      (hi.fst.prod hi.snd.fst)
  have hd : Jet g.delta zeroX (0,t,u) (u-t) := (hi.snd.snd.sub hg).change
    (by change u-lastD g.curve tip*t = _;rw [g.dc_tip,one_mul])
  have hb := Jet.of_has (f.smooth.differentiable (by norm_num) zeroX).hasFDerivAt ((0:Settings),t,u)
  exact (hi.fst.prod ((hi.snd.fst.mul hb.fst.exp).prod (hd.mul hb.snd.exp))).change (by
    simp [f.b0])

lemma nonsingular (v : Bundle) (he : fderiv ℝ f.rect zeroX v = 0) : v = 0 := by
  have h : Jet f.rect zeroX v 0 := ⟨f.smooth_rect.differentiable (by norm_num) _,he⟩
  have hv : v.1 = 0 := (Jet.identity _ _).fst.eq.symm.trans h.fst.eq
  rw [show v = (0,v.2.1,v.2.2) by rw [← hv]] at he
  have hh := (f.origin_jet v.2.1 v.2.2).eq.symm.trans he
  have ht : v.2.1 = 0 := congrArg (fun z : Bundle => z.2.1) hh
  have hu : v.2.2 - v.2.1 = 0 := congrArg (fun z : Bundle => z.2.2) hh
  exact Prod.ext hv (Prod.ext ht ((sub_eq_zero.mp hu).trans ht))

end Graph.Correction

structure Frame (c : ℝ) where
  g : Graph c
  f : Graph.Correction g
  back : Bundle → Bundle
  inv : InverseAt f.rect back 17 zeroX

theorem frame (c : ℝ) : Nonempty (Frame c) := by
  obtain ⟨g⟩ := graph c
  obtain ⟨f⟩ := g.correction
  obtain ⟨b,hb⟩ := inverse_at (n := 16) f.smooth_rect.contDiffAt f.nonsingular
  exact ⟨⟨g,f,b,hb⟩⟩

namespace Frame
variable (r : Frame c)

@[simp] lemma back0 : r.back zeroX = zeroX := by simpa using r.inv.left.self_of_nhds
lemma back_c : ContDiffAt ℝ 17 r.back zeroX := by simpa using r.inv.smooth
lemma back_t : Tendsto r.back (𝓝 zeroX) (𝓝 zeroX) := by
  simpa using r.back_c.continuousAt.tendsto
lemma right : ∀ᶠ x in 𝓝 zeroX, r.f.rect (r.back x) = x := by simpa using r.inv.right

lemma back_jet (t u : ℝ) : Jet r.back zeroX (0,t,u) (0,t,u+t) := by
  have h := InverseAt.pullback (n := 16) r.inv (r.f.origin_jet t (u+t))
  simpa using h

lemma law : ∀ᶠ x in 𝓝 zeroX, Jet r.back x (r.g.model x) (field c (r.back x)) := by
  filter_upwards [r.right,r.back_t.eventually r.f.law,
    r.back_t.eventually (r.inv.eventually r.f.smooth_rect.continuous.continuousAt)]
      with x he hf hi
  have h := InverseAt.pullback (n := 16) hi hf
  change Jet r.back (r.f.rect (r.back x)) (r.g.model (r.f.rect (r.back x))) _ at h
  rwa [he] at h

lemma factors : ∀ᶠ x in 𝓝 zeroX, (r.back x).1 = x.1 ∧
    (r.back x).2.1 = x.2.1*Real.exp (-(r.f.b (r.back x)).1) ∧
    (r.back x).2.2 = r.g.curve (x.1,(r.back x).2.1)+x.2.2*Real.exp (-(r.f.b (r.back x)).2) := by
  filter_upwards [r.right] with x hx
  have hp := congrArg Prod.fst hx
  change (r.back x).1 = x.1 at hp
  simp only [Graph.Correction.rect,Graph.flatten,Graph.delta,Graph.position,Prod.ext_iff] at hx
  refine ⟨hp,?_,?_⟩
  · rw [← hx.2.1,mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]
  rw [← hx.2.2,← hp,mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]
  ring

lemma axis : ∀ᶠ x in 𝓝 tip, r.back (x.1,x.2,0) = (x.1,x.2,r.g.curve x) := by
  have ht : Tendsto (fun x : Family => (x.1,x.2,r.g.curve x)) (𝓝 tip) (𝓝 zeroX) := by
    simpa only [r.g.curve_tip] using
      (continuous_fst.prodMk (continuous_snd.prodMk r.g.curve_c.continuous)).tendsto tip
  simpa only [r.f.on_graph] using ht.eventually r.inv.left

end Frame
end CrossZero.UpperArc.Corner
