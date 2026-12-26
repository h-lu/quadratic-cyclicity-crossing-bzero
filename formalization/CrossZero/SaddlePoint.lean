module

public import CrossZero.InvariantSlope
public import CrossZero.NegativeData
public import CrossZero.Normalization
public import CrossZero.Event

@[expose] public section

/-! The actual moving saddle over the left end of a finite graphic.
Here the second coordinate is q, shifted up by one from y. -/
noncomputable section
open Filter Set Topology
open scoped ContDiff
namespace CrossZero.Saddle
open Power.Negative

def ref (d : ℝ) := base (-d/2)

def X (p : Params) (x v : ℝ) := 1-v-p.k*v^2+(p.b+p.α*v)*x+p.B*x^2
def Y (p : Params) (x v : ℝ) := x*v+p.δ

theorem field (p : Params) (x v : ℝ) :
    p.field.eval (x,v-1) = (X p x v, Y p x v) := by
  rw [Params.field, Y_eval]
  simp [X,Y,q]

@[simp] lemma ref_X (d x v : ℝ) : X (ref d) x v = 1-v-d/2*x^2 := by
  simp [X, Params.k, Params.B, Params.b, Params.α, ref, base]; ring

@[simp] lemma ref_Y (d x v : ℝ) : Y (ref d) x v = x*v := by
  simp [Y, Params.δ, ref, base]

structure Point (d : ℝ) where
  small_d : Power.Negative.small d
  x : Params → ℝ
  v : Params → ℝ
  x0 : x (ref d) = -rad d
  v0 : v (ref d) = 0
  xc : ContDiffAt ℝ (⊤:ℕ∞) x (ref d)
  vc : ContDiffAt ℝ (⊤:ℕ∞) v (ref d)
  zero : ∀ᶠ p in 𝓝 (ref d), X p (x p) (v p) = 0 ∧ Y p (x p) (v p) = 0

variable {d : ℝ}

theorem point (h : Power.Negative.small d) : Nonempty (Point d) := by
  let F : Params × ℝ → ℝ := fun z => X z.1 z.2 (-z.1.δ / z.2)
  have hr := rad_pos h
  have hne := neg_ne_zero.mpr hr.ne'
  have hc : ContDiffAt ℝ (⊤:ℕ∞) F (ref d,-rad d) := by
    unfold F X Params.δ Params.α Params.b Params.k Params.B
    fun_prop (disch := exact hne)
  have he : F (ref d,-rad d) = 0 := by
    simp only [F, ref_X, show (ref d).δ = 0 from rfl, neg_zero, zero_div, sub_zero,
      neg_sq, rad_sq h]
    have hd := h.1
    field_simp
    ring
  have hd : HasDerivAt (fun x => F (ref d,x)) (d * rad d) (-rad d) := by
    have heq : (fun x => F (ref d,x)) = (fun x => 1-d/2*x^2) := by
      ext x; simp [F, show (ref d).δ = 0 from rfl]
    rw [heq]
    exact ((((hasDerivAt_id' (-rad d)).pow 2).const_mul (d/2)).const_sub 1).congr_deriv
      (by ring)
  obtain ⟨x,hx,hxc,hz,_⟩ := implicit_time hc he hd (mul_pos h.1 hr).ne'
  have hn : x (ref d) ≠ 0 := hx.trans_ne hne
  refine ⟨⟨h,x,fun p => -p.δ / x p,hx,by simp [show (ref d).δ = 0 from rfl],
    hxc, ContDiffAt.div (by unfold Params.δ; fun_prop) hxc hn,?_⟩⟩
  filter_upwards [hz,hxc.continuousAt.eventually_ne hn] with p hp hp'
  exact ⟨hp, by rw [Y,mul_div_cancel₀ _ hp',neg_add_cancel]⟩

namespace Point
variable (e : Point d)

lemma v_zero : ∀ᶠ p in 𝓝 (ref d), p.δ = 0 → e.v p = 0 := by
  have hn := e.x0.trans_ne (neg_ne_zero.mpr (rad_pos e.small_d).ne')
  filter_upwards [e.zero, e.xc.continuousAt.eventually_ne hn] with p hp he hδ
  have hy := hp.2
  rwa [Y,hδ,add_zero,mul_eq_zero,or_iff_right he] at hy

def A (p : Params) := p.b+p.α*e.v p+2*p.B*e.x p
def C (p : Params) := -1-2*p.k*e.v p+p.α*e.x p

@[simp] lemma A0 : e.A (ref d) = d * rad d := by
  rw [A,e.x0,e.v0]
  change 0+0*0+2*(-d/2)*(-rad d) = _
  ring

@[simp] lemma C0 : e.C (ref d) = -1 := by
  rw [C,e.v0]
  change -1-2*0*0+0*e.x (ref d) = _
  ring

lemma Ac : ContDiffAt ℝ (⊤:ℕ∞) e.A (ref d) := by
  unfold A Params.b Params.α Params.B
  have := e.xc; have := e.vc; fun_prop

lemma Cc : ContDiffAt ℝ (⊤:ℕ∞) e.C (ref d) := by
  unfold C Params.k Params.α
  have := e.xc; have := e.vc; fun_prop

lemma shifted : ∀ᶠ p in 𝓝 (ref d), ∀ u w : ℝ,
    X p (e.x p+u) (e.v p+w) = e.A p*u + e.C p*w + p.B*u^2+p.α*u*w-p.k*w^2 ∧
    Y p (e.x p+u) (e.v p+w) = e.v p*u + e.x p*w + u*w := by
  filter_upwards [e.zero] with p hp u w
  unfold X Y A C
  unfold X Y at hp
  constructor
  · linear_combination hp.1
  · linear_combination hp.2

end Point
end CrossZero.Saddle
