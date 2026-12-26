module

public import CrossZero.UpperScaled

@[expose] public section

/-! Positive time change on the entire regular upper arc, before it
reaches the chosen horizontal cut. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc
open Horizontal Fiber
variable {p : Settings} {c a k s T : ℝ} {z : Plane}

def speed (c : ℝ) (p : Settings) (z : Plane) :=
  let w := scaled c p (cart p.k z); -(w.1+p.k*z.1*w.2)/base p.k z.2

def step (c : ℝ) (p : Settings) (z : Plane) : Plane :=
  (1,(scaled c p (cart p.k z)).2/speed c p z)

lemma speed_limit (c a k : ℝ) (z : Plane) (hb : 0 < base k z.2) :
    speed c (atLimit a k) z = z.2 * D a k z.1 := by
  simp only [speed,scaled_zero,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,linear,
    show (atLimit a k).k = k from rfl,cart]
  field_simp
  unfold base D
  ring

lemma step_limit (c a k : ℝ) (z : Plane) (hb : 0 < base k z.2) (hy : 0 < z.2) :
    step c (atLimit a k) z = (1,-z.1*base k z.2/D a k z.1) := by
  rw [step,speed_limit _ _ _ _ hb,scaled_zero]
  exact Prod.ext rfl (mul_div_mul_left _ _ hy.ne')

lemma cart_jet (hb : 0 < base p.k z.2) (hs : 0 < speed c p z) :
    Jet (cart p.k) z (step c p z)
      ((speed c p z)⁻¹ • scaled c p (cart p.k z)) := by
  have hi := Jet.identity z (step c p z)
  refine ((hi.fst.neg.mul ((Jet.const _ _ 1).add (hi.snd.scalar p.k))).prod hi.snd).change ?_
  let w := scaled c p (cart p.k z)
  have he : speed c p z * base p.k z.2 = -(w.1+p.k*z.1*w.2) :=
    div_mul_cancel₀ _ hb.ne'
  refine Prod.ext ?_ ?_
  · change -z.1*(0+p.k*(w.2/speed c p z))+ -1*base p.k z.2 = (speed c p z)⁻¹*w.1
    field_simp
    linear_combination -he
  · exact div_eq_inv_mul _ _

lemma jet_scale {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x v : E} {w : F} (h : Jet f x v w) (a : ℝ) : Jet f x (a • v) (a • w) :=
  ⟨h.diff,by rw [map_smul,h.eq]⟩

def returnPoint (c : ℝ) (p : Settings) (z : Plane) := original (c*p.m) (cart p.k z)

lemma return_jet (hc : 0 < c) (hm : 0 < p.m) (hb : 0 < base p.k z.2)
    (hs : 0 < speed c p z) (s : ℝ) :
    Jet (returnPoint c p) z (s • step c p z)
      ((s*(c*p.m)/speed c p z) • (p.actual c).field.eval (returnPoint c p z)) := by
  refine (jet_scale ((jet_scale (original_jet hc hm (cart p.k z)) _).comp
    (cart_jet hb hs)) s).change ?_
  rw [smul_smul,smul_smul]
  congr 1
  ring

abbrev Family := Settings × ℝ
abbrev FieldPoint := Family × Plane

def pathField (c : ℝ) (x : FieldPoint) := x.1.2 • step c x.1.1 x.2

def pathDomain (c : ℝ) := {x : FieldPoint | 0 < base x.1.1.k x.2.2 ∧
    0 < speed c x.1.1 x.2 ∧ (c*x.1.1.m)^2 < x.2.2}

lemma speed_c {r : ℕ∞ω} (c : ℝ) (x : FieldPoint) (h : 0 < base x.1.1.k x.2.2) :
    ContDiffAt ℝ r (fun y : FieldPoint => speed c y.1.1 y.2) x := by
  unfold speed scaled cart base Settings.a Settings.k Settings.m Settings.δ Settings.b Settings.g
  fun_prop (disch := exact h.ne')

lemma path_open (c : ℝ) : IsOpen (pathDomain c) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have hb : Continuous (fun x : FieldPoint => base x.1.1.k x.2.2) := by
    unfold base Settings.k;fun_prop
  have hy : Continuous (fun x : FieldPoint => (c*x.1.1.m)^2) := by
    unfold Settings.m;fun_prop
  exact (hb.continuousAt.eventually (lt_mem_nhds hx.1)).and
    (((speed_c (r := 1) c x hx.1).continuousAt.eventually (lt_mem_nhds hx.2.1)).and
      (hy.continuousAt.eventually_lt continuousAt_snd.snd hx.2.2))

lemma path_c {r : ℕ∞ω} (c : ℝ) (x : FieldPoint) (h : x ∈ pathDomain c) :
    ContDiffAt ℝ r (pathField c) x := by
  have hs := speed_c (r := r) c x h.1
  have hd : ContDiffAt ℝ r (fun y : FieldPoint => (scaled c y.1.1 (cart y.1.1.k y.2)).2) x := by
    simp only [scaled,cart,base,Settings.k,Settings.δ,Settings.m]
    fun_prop
  exact contDiffAt_fst.snd.smul (contDiffAt_const.prodMk (hd.div hs h.2.1.ne'))

end CrossZero.UpperArc
