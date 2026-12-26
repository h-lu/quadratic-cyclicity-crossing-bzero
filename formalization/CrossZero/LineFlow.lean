module

public import CrossZero.LineOffset
public import CrossZero.BottomReturn

@[expose] public section

/-! Regular arcs between two sections in Y>0, with the original
time parametrization recovered along every such arc. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff unitInterval
namespace CrossZero.UpperArc
open Horizontal Fiber
variable {p : Settings} {a c k l s T : ℝ} {z : Plane} {w : ℝ → Plane}

lemma Above.join {X : QuadField} {x y z : Plane} (h : Above X x y) (g : Above X y z) :
    Above X x z := by
  obtain ⟨T,ht,γ,hγ,h₀,h₁,hc⟩ := h
  obtain ⟨R,hr,η,hη,h₂,h₃,hd⟩ := g
  obtain ⟨u,hu,hl,hr'⟩ := hγ.join hη (h₁.trans h₂.symm)
  refine ⟨T+R,add_pos ht hr,u,hu,(hl _ ht.le).trans h₀,?_,?_⟩
  · rw [hr' _ (by linarith),add_sub_cancel_left,h₃]
  intro t he
  rcases le_total t T with h|h
  · rw [hl t h];exact hc t ⟨he.1,h⟩
  rw [hr' t h]
  exact hd _ ⟨sub_nonneg.mpr h,by linarith [he.2]⟩

namespace Bridge
def domain (c : ℝ) : Set FieldPoint := {x | (c*x.1.1.m)^2 < x.2.2}
def rhs (c : ℝ) (x : FieldPoint) : Plane := (x.1.2/x.2.2) • scaled c x.1.1 x.2
def finish (c : ℝ) := endMap (rhs c) (domain c)

lemma domain_open (c : ℝ) : IsOpen (domain c) := by
  unfold domain Settings.m
  exact isOpen_lt (by fun_prop) (by fun_prop)

lemma rhs_c {j : ℕ∞ω} (c : ℝ) (x : FieldPoint) (h : x ∈ domain c) :
    ContDiffAt ℝ j (rhs c) x := by
  have hh : 0 < x.2.2 := (sq_nonneg _).trans_lt h
  unfold rhs scaled Settings.m Settings.a Settings.b Settings.g Settings.k Settings.δ
  fun_prop (disch := exact hh.ne')

lemma actual (hc : 0 < c) (hm : 0 < p.m) (hs : 0 < s)
    (h : Arc (rhs c) (domain c) (p,s) z w) :
    Above (p.actual c).field (original (c*p.m) z) (original (c*p.m) (w 1)) := by
  let a (t : ℝ) := s/(w t).2*(c*p.m)
  have hp (t) (ht : t ∈ I) : 0 < (w t).2 := (sq_nonneg _).trans_lt (h.mem t ht)
  have ha (t) (ht : t ∈ I) : 0 < a t := mul_pos (div_pos hs (hp t ht)) (mul_pos hc hm)
  have hv : ContinuousOn a I := fun t ht =>
    ((continuousAt_const.div (h.ode t ht).continuousAt.snd (hp _ ht).ne').mul
      continuousAt_const).continuousWithinAt
  let γ := fun t => original (c*p.m) (w t)
  have hd (t) (ht : t ∈ I) :
      HasDerivAt γ (a t • (p.actual c).field.eval (γ t)) t := by
    have he := (jet_scale (original_jet hc hm (w t)) (s/(w t).2)).along (h.ode t ht)
    rw [smul_smul] at he
    exact he
  obtain ⟨R,hR,η,hη,h₀,h₁,he⟩ := Saddle.reclock ha hv hd
  refine ⟨R,hR,η,hη,?_,h₁,?_⟩
  · rw [h₀];unfold γ;rw [h.start]
  intro t ht
  obtain ⟨u,hu,hu'⟩ := he t ht
  rw [hu'];unfold γ;rw [original_q,one_lt_div (pow_pos (mul_pos hc hm) 2)]
  exact h.mem u hu

lemma evaluated (c s a k : ℝ) (z : Plane) (hz : 0 < z.2) :
    rhs c ((atLimit a k,s),z) = s • linear a k z := by
  rw [rhs,scaled_zero,smul_smul,div_mul_cancel₀ _ hz.ne']

lemma arc_off (h : Ray a k l) (hw : Arc (rhs c) (domain c) (atLimit a k,s) z w) :
    off k l (w 1) = off k l z*Real.exp (-(l*s)) := by
  let f (t : ℝ) := off k l (w t)*Real.exp (l*s*t)
  have hd (t : ℝ) (ht : t ∈ I) : HasDerivAt f 0 t := by
    have he := hw.ode t ht
    rw [evaluated _ _ _ _ _ ((sq_nonneg _).trans_lt (hw.mem t ht))] at he
    have hx := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t he
    have hy := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t he
    have hu : HasDerivAt (fun r => off k l (w r)) (-l*s*off k l (w t)) t := by
      apply (hx.add (((hy.const_mul k).const_add 1).div_const l)).congr_deriv
      simp only [ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd',Prod.smul_fst,
        Prod.smul_snd,smul_eq_mul]
      linear_combination s*h.off_linear (w t)
    apply (hu.mul ((hasDerivAt_id' t).const_mul (l*s)).exp).congr_deriv
    ring
  obtain ⟨t,_,hh⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) zero_lt_one
    (fun t ht => (hd _ ht).continuousAt.continuousWithinAt)
    (fun t ht => hd t (Ioo_subset_Icc_self ht))
  have he : f 1 = f 0 := by simpa using (sub_eq_zero.mp (by simpa using hh.symm : f 1-f 0 = 0))
  simp only [f,hw.start,mul_zero,Real.exp_zero,mul_one] at he
  rw [Real.exp_neg,← div_eq_mul_inv,eq_div_iff (Real.exp_pos _).ne']
  exact he

end Bridge
end CrossZero.UpperArc
