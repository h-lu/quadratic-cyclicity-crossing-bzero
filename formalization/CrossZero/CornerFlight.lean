module

public import CrossZero.CornerAttenuation
public import CrossZero.ReclockInterval

@[expose] public section

/-! Both halves of the central flight, with the actual clock and
the full above-bottom condition. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CrossZero.UpperArc.Corner
open Horizontal Fiber Saddle
variable {c s t u v a w κ y : ℝ} {p : Settings} {x : Family} {z : Plane}

variable {r : Frame c}

lemma backwards {X : QuadField} {y : Plane} (h : Above ((-1:ℝ) • X) z y) :
    Above X y z := by
  obtain ⟨T,hT,γ,hγ,h₀,h₁,hh⟩ := h
  exact ⟨T,hT,_,hγ.unreverse,by simpa using h₁,by simpa using h₀,
    fun _ ht => hh _ ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩⟩

lemma mirror {y : Plane} (h : Above ((-1:ℝ) • (p.actual c).field) z y) :
    Above (p.flip.actual c).field (Params.reflect z) (Params.reflect y) := by
  obtain ⟨T,hT,γ,hγ,h₀,h₁,hh⟩ := h
  rw [Settings.flip_actual]
  refine ⟨T,hT,Params.reflect ∘ γ,fun t ht => ?_,by simp [h₀],by simp [h₁],hh⟩
  simpa using reflect_deriv (hγ t ht)

namespace Frame
variable (r : Frame c)

def read (p : Settings) (y v : ℝ) :=
  original (c*p.m) (point c p (r.back (p,y,v)).2)
def Safe (x : Bundle) := (r.back x).1 = x.1 ∧
  (0 < x.2.1 → 0 < (r.back x).2.1) ∧ (c*x.1.m)^2*(r.back x).2.1 < 1 ∧
  Jet r.back x (r.g.model x) (field c (r.back x))

lemma safe : ∀ᶠ x in 𝓝 zeroX, r.Safe x := by
  have hc : ContinuousAt (fun x : Bundle => (c*x.1.m)^2*(r.back x).2.1) zeroX := by
    exact (show ContinuousAt (fun x : Bundle => (c*x.1.m)^2) zeroX by unfold Settings.m;fun_prop).mul
      r.back_c.continuousAt.snd.fst
  filter_upwards [r.factors,r.law,hc.eventually
    (gt_mem_nhds (show (c*zeroX.1.m)^2*(r.back zeroX).2.1 < 1 by simp))]
      with x hx hl hh
  exact ⟨hx.1,fun ht => hx.2.1.trans_gt (mul_pos ht (Real.exp_pos _)),hh,hl⟩

lemma flight {l : ℝ} {V : ℝ → ℝ} (hc : 0 < c) (hm : 0 < p.m)
    (hl : l < u)
    (he : ∀ x ∈ Icc l u, r.Safe (p,x,V x) ∧ 0 < x ∧ 0 < r.g.curve (p,x) ∧
      HasDerivAt V (-r.g.decay (p,x)*V x/(x*r.g.curve (p,x))) x) :
    Above ((-1:ℝ) • (p.actual c).field) (r.read p l (V l)) (r.read p u (V u)) := by
  let I (x : ℝ) : Bundle := (p,x,V x)
  let Y (x : ℝ) := x*r.g.curve (p,x)
  let z (x : ℝ) := (r.back (I x)).2
  let α (x : ℝ) := (Y x)⁻¹*((z x).1*(c*p.m))
  let γ (x : ℝ) := r.read p x (V x)
  have hh (x) (hx : x ∈ Icc l u) :
      0 < α x ∧ ContinuousAt α x ∧ 1 < q (γ x) ∧
      HasDerivAt γ (α x • ((-1:ℝ) • (p.actual c).field).eval (γ x)) x := by
    obtain ⟨hs,ht,hg,hV⟩ := he _ hx
    have hy : 0 < Y x := mul_pos ht hg
    have hi : HasDerivAt I ((Y x)⁻¹ • r.g.model (I x)) x := by
      refine ((hasDerivAt_const x p).prodMk ((hasDerivAt_id' x).prodMk hV)).congr_deriv ?_
      simp only [Graph.model,I,Y,Prod.smul_mk,smul_zero,smul_eq_mul,
        inv_mul_cancel₀ (mul_pos ht hg).ne',div_eq_inv_mul]
    have hz : HasDerivAt z ((Y x)⁻¹ • (field c (p,z x)).2) x := by
      have hj := (UpperArc.jet_scale hs.2.2.2.snd (Y x)⁻¹).along (γ := I) hi
      have h₁ : (r.back (I x)).1 = p := hs.1
      have h₂ : r.back (I x) = (p,z x) := Prod.ext h₁ rfl
      change HasDerivAt z ((Y x)⁻¹ • (field c (r.back (I x))).2) x at hj
      rwa [h₂] at hj
    have hp : 0 < (z x).1 := hs.2.1 ht
    have hb : ContinuousAt Y x :=
      continuousAt_id.mul (r.g.curve_c.continuous.continuousAt.comp (f := fun x => (p,x))
        (continuousAt_const.prodMk continuousAt_id))
    refine ⟨mul_pos (inv_pos.mpr hy) (mul_pos hp (mul_pos hc hm)),
      (hb.inv₀ hy.ne').mul (hz.continuousAt.fst.mul continuousAt_const),?_,?_⟩
    · unfold γ read
      rw [original_q,one_lt_div (pow_pos (mul_pos hc hm) 2)]
      exact (lt_div_iff₀ hp).mpr hs.2.2.1
    have hd := (UpperArc.jet_scale (read_jet hc hm hp) (Y x)⁻¹).along (γ := z) hz
    refine hd.congr_deriv ?_
    rw [QuadField.eval_smul,smul_smul,smul_smul]
    change _ • (p.actual c).field.eval (γ x) = _
    congr 1
    unfold α
    ring
  obtain ⟨T,hT,η,hη,h₀,h₁,hu⟩ := reclock_Icc hl (fun x hx => (hh x hx).1)
    (fun x hx => (hh x hx).2.1.continuousWithinAt) (fun x hx => (hh x hx).2.2.2)
  refine ⟨T,hT,η,hη,h₀,h₁,?_⟩
  intro t ht
  obtain ⟨x,hx,hx',_⟩ := hu _ ht
  rw [hx']
  exact (hh _ hx).2.2.1

end Frame
end CrossZero.UpperArc.Corner
