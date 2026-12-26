module

public import CrossZero.TriangleBridge
public import CrossZero.CenterAxis

@[expose] public section

/-! Specialize the invariant line to the exact second centre axis
in the comparison parameters. No division by the vanishing scale
is needed for the root selected in this chart. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc
open Horizontal Fiber
variable {p : Settings} {c k l y τ a : ℝ} {z : Plane} {K : Set BasePoint} {n : ℕ}

namespace Center
variable {T : ℝ}

def β (c : ℝ) (x : Slice) := -x.2*shape c x.1
def g₀ (c : ℝ) (x : Slice) := x.1.1.2/Mixed.gain (coeff c x.1)
def discr (c : ℝ) (x : Slice) := β c x^2-4*g₀ c x
def larger (c : ℝ) (x : Slice) := (β c x+Real.sqrt (discr c x))/2
def info (c : ℝ) (x : Slice) : Triangle.Info :=
  ((axis c x).1,x.1.1.2*shape c x.1,β c x,larger c x)

lemma larger_base (c T : ℝ) (h : Ray a k l) (hp : 0 < 2*l+a) :
    discr c (basePt k T,a) = (2*l+a)^2 ∧ larger c (basePt k T,a) = l := by
  have he := h.root
  unfold cubic at he
  have h₁ : β c (basePt k T,a) = -a := by simp [β]
  have h₂ : g₀ c (basePt k T,a) = k := by rw [g₀,coeff0,Mixed.gain_zero,div_one];rfl
  have hd : discr c (basePt k T,a) = (2*l+a)^2 := by
    rw [discr,h₁,h₂]
    linear_combination -4*he
  exact ⟨hd,by rw [larger,h₁,hd,Real.sqrt_sq hp.le];ring⟩

lemma base_c (c a k T : ℝ) :
    ContinuousAt (β c) (basePt k T,a) ∧ ContinuousAt (g₀ c) (basePt k T,a) := by
  let z (x : Slice) := normalized c x.1 x.2 0 0 0
  have hc : ContinuousAt z (basePt k T,a) :=
    (normal_c c k T a 0 0 0 1).continuousAt.comp (x := (basePt k T,a))
      (f := fun x : Slice => (((x,0),0),0))
      (((continuousAt_id.prodMk continuousAt_const).prodMk continuousAt_const).prodMk continuousAt_const)
  have hu : (fun x => (z x).2.1.b) = β c := by funext x;simp [z,normalized,normal,β,Settings.b]
  have hv : (fun x => (z x).2.1.g) = g₀ c := by funext x;simp [z,normalized,normal,g₀,Settings.g]
  rw [← hu,← hv]
  exact ⟨hc.snd.fst.snd.fst.snd,hc.snd.fst.snd.snd.fst⟩

lemma data_c (c a k T : ℝ) :
    ContinuousAt (discr c) (basePt k T,a) ∧ ContinuousAt (info c) (basePt k T,a) := by
  obtain ⟨hu,hv⟩ := base_c c a k T
  have hd : ContinuousAt (discr c) (basePt k T,a) := by unfold discr;fun_prop
  have hi : ContinuousAt (larger c) (basePt k T,a) := by unfold larger;fun_prop
  have hs : ContinuousAt (fun x : Slice => shape c x.1) (basePt k T,a) :=
    (shape_c c k T 1).continuousAt.comp (x := (basePt k T,a)) (f := Prod.fst) continuousAt_fst
  have ha := axis_c c a k T
  exact ⟨hd,by unfold info;fun_prop⟩

lemma info_t (c T : ℝ) (h : Ray a k l) (hp : 0 < 2*l+a) :
    Tendsto (info c) (𝓝 (basePt k T,a)) (𝓝 (Triangle.start a k l)) := by
  have he := (data_c c a k T).2.tendsto
  have hv : info c (basePt k T,a) = Triangle.start a k l := by
    rw [info,axis0,(larger_base c T h hp).2,β,shape0,mul_one,mul_one]
    rfl
  rwa [hv] at he

lemma triangle_axis (c T : ℝ) (h : Ray a k l) (hp : 0 < 2*l+a) :
    ∀ᶠ x in 𝓝 (basePt k T,a), x.1 ∈ cone →
      Triangle.On c (info c x).1 (info c x).2 := by
  have hl := larger_base c T h hp
  have hg : ContinuousAt (larger c) (basePt k T,a) := (data_c c a k T).2.snd.snd.snd
  filter_upwards [continuousAt_fst.eventually (ok c k T),
    hg.eventually (lt_mem_nhds (hl.2.trans_gt h.pos)),
    (data_c c a k T).1.eventually (lt_mem_nhds (hl.1.trans_gt (sq_pos_of_pos hp)))]
    with x hv hl' hd hm
  have h₁ : shape c x.1*(1+(c*x.1.1.1)^2*(x.1.1.2*shape c x.1)) = 1 := by
    rw [← mul_assoc]
    exact q₀_identity hv.1.le
  have h₂ : Mixed.gain (coeff c x.1) * shape c x.1 =
      1+2*(c*x.1.1.1)^2*(x.1.1.2*shape c x.1) := by
    rw [Mixed.gain,show q₀ (coeff c x.1) = shape c x.1 from rfl,
      div_mul_cancel₀ _ (left_ne_zero_of_mul_eq_one h₁),coeff];ring
  have hs : star c x.1 = x.1.1.1^2*g₀ c x := by rw [star,g₀,mul_div_assoc]
  have hz : 0 < x.1.1.1 := hm
  refine ⟨hm,hl',rfl,?_,?_,?_,?_,?_⟩
  · change x.1.1.2 = x.1.1.2*shape c x.1*(1+(c*x.1.1.1)^2*(x.1.1.2*shape c x.1))
    rw [mul_assoc,h₁,mul_one]
  · change x.2 = -(-x.2*shape c x.1)*(1+(c*x.1.1.1)^2*(x.1.1.2*shape c x.1))
    rw [neg_mul x.2,neg_neg,mul_assoc,h₁,mul_one]
  · change 0-x.1.1.1*x.2*shape c x.1 = x.1.1.1*(-x.2*shape c x.1)
    ring
  · change (0+star c x.1)*(1+2*(c*x.1.1.1)^2*(x.1.1.2*shape c x.1)) =
      x.1.1.1^2*(x.1.1.2*shape c x.1)
    rw [← h₂,zero_add,star,← mul_assoc,div_mul_cancel₀ _ hv.2.ne',mul_assoc]
  change larger c x^2-β c x*larger c x+(0+star c x.1)/x.1.1.1^2 = 0
  rw [zero_add,hs,mul_div_cancel_left₀ _ (pow_ne_zero _ hz.ne'),larger]
  have he := Real.sq_sqrt hd.le
  change Real.sqrt (discr c x)^2 = β c x^2-4*g₀ c x at he
  linear_combination he/4

end Center
end CrossZero.UpperArc
