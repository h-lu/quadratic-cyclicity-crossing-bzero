module

public import CrossZero.RamifiedBox

@[expose] public section

/-! An orbit certificate in exact logarithmic coordinates, together
with the inclusion in any prescribed neighborhood of the saddle. -/
noncomputable section
open Set Filter Topology Real
open scoped ContDiff unitInterval
namespace CrossZero.Ramified
variable {P : Type} {p : P}

def Flight (r : State P → ℝ) (O : State P → Prop) (p : P) (a b : ℝ × ℝ) :=
  ∃ u v K : ℝ → ℝ, (u 0,v 0) = a ∧ (u 1,v 1) = b ∧
    ∀ s ∈ I, 0 < u s ∧ 0 < v s ∧ 0 < K s ∧ ContinuousAt K s ∧ O (p,u s,v s) ∧
      HasDerivAt u (K s*u s) s ∧ HasDerivAt v (-K s*r (p,u s,v s)*v s) s

def raise (J : ℕ) (z : State P) : State P := (z.1,z.2.1^J,z.2.2)

def accelerate (J : ℕ) (r : State P → ℝ) (z : State P) := (J:ℝ) * r (raise J z)

lemma Flight.raise {J : ℕ} {r : State P → ℝ} {O : State P → Prop} {x y t w : ℝ}
    (h : Flight (accelerate J r) (O ∘ Ramified.raise J) p (x,y) (t,w)) (hj : 0 < J) :
    Flight r O p (x^J,y) (t^J,w) := by
  obtain ⟨u,v,K,ha,hb,hh⟩ := h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj ha
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hb
  refine ⟨fun s => u s^J,v,fun s => (J:ℝ)*K s,rfl,rfl,?_⟩
  intro s hs
  obtain ⟨hu,hv,hk,hc,ho,h₁,h₂⟩ := hh _ hs
  refine ⟨pow_pos hu _,hv,mul_pos (by positivity) hk,continuousAt_const.mul hc,ho,?_,?_⟩
  · apply (h₁.pow J).congr_deriv
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    simp only [Nat.succ_sub_one,pow_succ]
    ring
  · apply h₂.congr_deriv
    simp only [accelerate,Ramified.raise]
    ring

namespace Transit
variable [NormedAddCommGroup P] [NormedSpace ℝ P] (c : Transit p)
  {O : State P → Prop} {x : Input P} {y : ℝ → ℝ}

lemma follow (hj : x.j ∈ Ioo (0:ℝ) 1) (ht : 0 < x.t) (hw : 0 < x.W)
    (hy : ∀ s ∈ I, HasDerivAt y (c.rhs (x,s,y s)) s)
    (he : ∀ s ∈ I, c.Good (c.path x y s) ∧ O (c.path x y s)) :
    Flight c.rate O x.1 (c.path x y 0).2 (c.path x y 1).2 := by
  refine ⟨x.u,c.w x y,x.K,rfl,rfl,?_⟩
  intro s hs
  have hr := hj.1.trans_le (Input.r_mem hj.2.le hs).1
  have hv : 0 < c.w x y s := by unfold Form.w Form.amp;positivity
  have hc : ContinuousAt x.K s :=
    continuousAt_const.div (x.r_der s).continuousAt hr.ne'
  obtain ⟨⟨hf,hh⟩,ho⟩ := he s hs
  exact ⟨div_pos ht hr,hv,div_pos (sub_pos.mpr hj.2) hr,hc,ho,Input.u_der hr,
    c.w_der hr (hy s hs) hh hf⟩

end Transit
end CrossZero.Ramified
